/-
thash_values::<16>'s address serialization, part A (0x219100 to 0x219164), and the stepping
helpers the later parts share.
-/
import Harness.Sha2.ThashVals16Vec
open Arm64 ProofLib Harness.MemOps Harness.Adrs

namespace Harness.Sha2.ThashVals16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16

arm64_proof_prelude

theorem join64 (a : BitVec 64) (lo hi : BitVec 32) (R : SepProp) :
    ((a + 16#64) ↦₃₂ lo) ∗ (((a + 20#64) ↦₃₂ hi) ∗ R) = ((a + 16#64) ↦₆₄ (hi ++ lo)) ∗ R := by
  rw [pointsTo64_eq_pointsToBytes, pointsTo32_eq_pointsToBytes, pointsTo32_eq_pointsToBytes]
  have h : unpack64 (hi ++ lo) = unpack32 lo ++ unpack32 hi := by
    simp only [unpack64, unpack32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_bits
  rw [h, pointsToBytes_append, ← sepConj_assoc, show a + 16#64 + BitVec.ofNat 64 (unpack32 lo).length = a + 20#64 by simp [unpack32]]

theorem or1 (x : BitVec 64) (h : (x &&& 15#64) = 0#64) : x + 16#64 ||| 1#64 = x + 17#64 := by
  have h' : (x &&& 15#64).toNat = 0 := by rw [h]; rfl
  rw [BitVec.toNat_and] at h'
  change x.toNat &&& 15 = 0 at h'
  have e : x.toNat &&& 15 = x.toNat % 16 := Nat.and_two_pow_sub_one_eq_mod x.toNat 4
  have h2 : (x + 16#64) &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_add]
    change ((x.toNat + 16) % 2 ^ 64 &&& 1) = 0
    rw [Nat.and_one_is_mod]
    omega
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ h2, BitVec.add_assoc]
  rfl

theorem gA128 (x y : BitVec 64) (i : Nat) :
    @BitVec.getLsbD 128 (x ++ y) i = if i < 64 then y.getLsbD i else x.getLsbD (i - 64) := by
  rw [BitVec.getLsbD_append]
theorem gA64 (x y : BitVec 32) (i : Nat) :
    @BitVec.getLsbD 64 (x ++ y) i = if i < 32 then y.getLsbD i else x.getLsbD (i - 32) := by
  rw [BitVec.getLsbD_append]

theorem gA96 (x : BitVec 96) (y : BitVec 32) (i : Nat) :
    @BitVec.getLsbD 128 (@HAppend.hAppend (BitVec 96) (BitVec 32) (BitVec 128) BitVec.instHAppendHAddNat x y) i =
      if i < 32 then y.getLsbD i else x.getLsbD (i - 32) := by
  rw [BitVec.getLsbD_append]
theorem gA64_32 (x : BitVec 64) (y : BitVec 32) (i : Nat) :
    @BitVec.getLsbD 96 (@HAppend.hAppend (BitVec 64) (BitVec 32) (BitVec 96) BitVec.instHAppendHAddNat x y) i =
      if i < 32 then y.getLsbD i else x.getLsbD (i - 32) := by
  rw [BitVec.getLsbD_append]

theorem rv_w (s : State) (i j : BitVec 5) (v : BitVec 128) :
    (s.writeVReg128 i v).readVReg128 j = if j = i then v else s.readVReg128 j := rfl
theorem rv_r64 (s : State) (r : Reg) (j : BitVec 5) (v : BitVec 64) :
    (s.writeReg64 r v).readVReg128 j = s.readVReg128 j := rfl
theorem rv_pc (s : State) (j : BitVec 5) (v : BitVec 64) :
    (s.setPC v).readVReg128 j = s.readVReg128 j := rfl
theorem rv_mem (s : State) (j : BitVec 5) (m : Memory) :
    (s.setMem m).readVReg128 j = s.readVReg128 j := rfl

set_option hygiene false in
macro "k_stepped10" : tactic => `(tactic| (
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]))

set_option hygiene false in
/-- A vector-register goal: unroll the model's lane loops, then bit-slice (hypotheses cleared first). -/
macro "vq2" : tactic => `(tactic| (
  try simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
    List.forIn_cons, List.forIn_nil, List.foldl_cons, List.foldl_nil, Id.run, bind_pure_comp,
    pure_bind, id_pure, id_bind, List.range_succ, List.range_zero, List.foldl_append,
    List.nil_append, List.cons_append, Int.reduceToNat, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd]
  try simp only [be32]
  bv_slice))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- 0x219100 to 0x219164: the address fields loaded, the tree's byte-swap broadcast and shifted. -/
theorem nA (s : State) (a bp : BitVec 64) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp w2 w3 : BitVec 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219100#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx22 : s.readReg64 (.gpr 22#5) = a) (hx23 : s.readReg64 (.gpr 23#5) = s.sp + 16#64)
    (hx21 : s.readReg64 (.gpr 21#5) = bp)
    (hnext : ∀ s' : State, s'.pc = 0x219164#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readVReg128 0#5 = (rev64 tree >>> 40) ++ (rev64 tree >>> 32) →
      s'.readVReg128 1#5 = (rev64 tree >>> 24) ++ (rev64 tree >>> 16) →
      s'.readVReg128 3#5 = (rev64 tree >>> 8) ++ rev64 tree →
      s'.readVReg128 4#5 = (rev64 tree >>> 56) ++ (rev64 tree >>> 48) →
      s'.readVReg128 2#5 = 0#64 ++ be32 w2 ++ be32 kp →
      s'.readReg64 (.gpr 0#5) = s.sp + 38#64 → s'.readReg64 (.gpr 1#5) = bp + 22#64 →
      s'.readReg64 (.gpr 2#5) = 16#64 → s'.readReg64 (.gpr 9#5) = 0x200000#64 →
      s'.readReg64 (.gpr 12#5) = s.sp + 17#64 →
      s'.readReg64 (.gpr 8#5) = BitVec.zeroExtend 64 typ ||| BitVec.zeroExtend 64 kp <<< 32 →
      s'.readReg64 (.gpr 10#5) = BitVec.zeroExtend 64 w3 →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s' (Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗ F) post) :
    SepWP Harness.Text.textProg target s (Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗ F) post := by
  have hcode := tv_hasCode
  have hor : s.sp + 16#64 ||| 1#64 = s.sp + 17#64 := by
    have h := hal; simp only [State.spAligned, beq_iff_eq] at h; exact or1 _ h
  simp only [Ad, Tables, Tab2] at hnext ⊢
  wp_sym_steps 5
  rw [join64]
  wp_sym_steps 10
  rw [← join64]
  wp_sym_steps 10
  apply hnext
  all_goals try (simp [wp_norm, hrun]; done)
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, ite_true, ite_false]; first | (rw [Vec.ush2d]; rfl) | (rw [Vec.ush2d0]; rfl)
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, ite_true, ite_false]; first | (rw [Vec.ush2d]; rfl) | (rw [Vec.ush2d0]; rfl)
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, ite_true, ite_false]; first | (rw [Vec.ush2d]; rfl) | (rw [Vec.ush2d0]; rfl)
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, ite_true, ite_false]; first | (rw [Vec.ush2d]; rfl) | (rw [Vec.ush2d0]; rfl)
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, ite_true, ite_false]
    clear hnext hor hx23 hx21 hx22 hpc hal hrun hcode; vq2
  · k_stepped10

end Harness.Sha2.ThashVals16
