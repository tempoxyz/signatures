/-
The hypertree loop of `slh_verify_with::<Shake, 16>` (`0x232bf8`), after `xmss_pk_from_sig`: the
new node copied from `sp + 0xa0` to `sp + 0x90`, the layer counter and signature offset advanced,
the next leaf and tree, and the loop branch.
-/
import Harness.Shake.Vfy16Code
import Harness.Shake.Xpk16Ok
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.Climb16

namespace Harness.Shake.Ht16

arm64_proof_prelude

macro "ht_gather_byte" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  iterate 8 (
    rcases j with _ | j
    · simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth])
  omega))

theorem w64_of32 (x : Nat) (h : x < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem heap_add (x y : Nat) :
    0x244638#64 + BitVec.ofNat 64 (x + y) = 0x244638#64 + BitVec.ofNat 64 x + BitVec.ofNat 64 y := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- What the loop tail leaves alone. -/
abbrev KT : List (BitVec 5) := [19#5, 20#5, 21#5, 23#5, 26#5, 27#5, 28#5, 29#5]

/-- The 64-bit `and` with the `h'`-bit mask is the leaf index. -/
theorem leaf_and64 (t hp : Nat) (ht : t < 2 ^ 64) (hp32 : hp ≤ 32) :
    BitVec.ofNat 64 t &&& BitVec.ofNat 64 (2 ^ hp - 1) = BitVec.ofNat 64 (t % 2 ^ hp) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : 2 ^ hp ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hp32
  have h2 : (2 ^ hp - 1) % 2 ^ 64 = 2 ^ hp - 1 := Nat.mod_eq_of_lt (by
    have : 2 ^ 32 < 2 ^ 64 := by decide
    omega)
  have h4 : t % 2 ^ 64 = t := Nat.mod_eq_of_lt ht
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, h2, h4, Nat.and_two_pow_sub_one_eq_mod]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (by omega))).symm

/-- A leaf below `2^32` has zero high 32 bits. -/
theorem leaf_hi_zero (t hp : Nat) (hp32 : hp ≤ 32) :
    (BitVec.ofNat 64 (t % 2 ^ hp) >>> 32 == 0#64) = true := by
  have h1 : 2 ^ hp ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hp32
  have h2 : t % 2 ^ hp < 2 ^ 32 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) h1
  simp only [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have : t % 2 ^ hp % 2 ^ 64 = t % 2 ^ hp := Nat.mod_eq_of_lt (by omega)
  rw [this]; omega

theorem tree_lsr64 (t hp : Nat) (ht : t < 2 ^ 64) (hp64 : hp < 64) :
    BitVec.ofNat 64 t >>> ((BitVec.ofNat 64 hp).toNat % 64) =
      BitVec.ofNat 64 (t >>> hp) := by
  have e : (BitVec.ofNat 64 hp).toNat % 64 = hp := by
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : hp < 2 ^ 64), Nat.mod_eq_of_lt hp64]
  rw [e]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) ht)).symm

theorem gather_lo (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 8) :
    unpack64 (BitVec.zeroExtend 64 c2 <<< 16 ||| BitVec.zeroExtend 64 c3 <<< 24 |||
        (BitVec.zeroExtend 64 c0 ||| BitVec.zeroExtend 64 c1 <<< 8) |||
      BitVec.setWidth 64
          (BitVec.setWidth 32 (BitVec.zeroExtend 64 c6 <<< 16) ||| BitVec.zeroExtend 32 c7 <<< 24 |||
            (BitVec.zeroExtend 32 c4 ||| BitVec.zeroExtend 32 c5 <<< 8)) <<< 32) =
      [c0, c1, c2, c3, c4, c5, c6, c7] := by
  simp only [unpack64, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ht_gather_byte

theorem gather_mid (c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8) :
    unpack64 (BitVec.zeroExtend 64 c10 <<< 16 ||| BitVec.zeroExtend 64 c11 <<< 24 |||
        (BitVec.zeroExtend 64 c8 ||| BitVec.zeroExtend 64 c9 <<< 8) |||
      BitVec.setWidth 64
          (BitVec.setWidth 32 (BitVec.zeroExtend 64 c14 <<< 16) ||| BitVec.zeroExtend 32 c15 <<< 24 |||
            (BitVec.zeroExtend 32 c12 ||| BitVec.zeroExtend 32 c13 <<< 8)) <<< 32) =
      [c8, c9, c10, c11, c12, c13, c14, c15] := by
  simp only [unpack64, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ht_gather_byte

theorem succ_ofNat (j : Nat) : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

theorem bne_pc (d j : Nat) (hd : d < 2 ^ 64) (hj : j < 2 ^ 64) (a b : BitVec 64) :
    (if (BitVec.ofNat 64 d != BitVec.ofNat 64 j) = true then a else b) = (if j = d then b else a) := by
  by_cases h : j = d
  · subst h; simp
  · have : BitVec.ofNat 64 d ≠ BitVec.ofNat 64 j := by
      intro e; have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
    simp [h, this]

theorem add_ofNat (a b : Nat) (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

set_option maxHeartbeats 64000000 in
/-- `0x232c34`: the node at `sp + 0xa0` gathered into `sp + 0x90`, `j + 1`, the next offset,
leaf and tree, and the loop branch on `j + 1 = d`. -/
theorem vtail (s : State) (out node : List (BitVec 8)) (hout : out.length = 16)
    (hnode : node.length = 16) (j d X t hp : Nat) (hj : j + 1 < 2 ^ 32) (hd : d < 2 ^ 32)
    (hX : (j + 1) * X < 2 ^ 64) (ht : t < 2 ^ 64) (hp32 : hp ≤ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232c34#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx21 : s.readReg64 (.gpr 21#5) = s.sp + 160#64)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 j)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (j * X))
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 X)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 t)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 hp)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (2 ^ hp - 1))
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d)
    (hnext : ∀ s' : State, s'.pc = (if j + 1 = d then 0x232ce4#64 else 0x232bf8#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (j + 1) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 ((j + 1) * X) →
      s'.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (t % 2 ^ hp) →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (t >>> hp) →
      KeepRegsV KT s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 144#64) ↦ₛ out) ∗ ((s.sp + 160#64) ↦ₛ out) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 144#64) ↦ₛ node) ∗ ((s.sp + 160#64) ↦ₛ out) ∗ F) post := by
  have hcode := Vfy16.vfy16_hasCode
  have hleaf := leaf_and64 t hp ht hp32
  have hhi := leaf_hi_zero t hp hp32
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, rfl⟩ := len16 out hout
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, rfl⟩ := len16 node hnode
  rw [split16 (s.sp + 144#64), pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64,
    show s.sp + 144#64 + 8#64 = s.sp + 152#64 from by bv_omega]
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 44
  rw [pointsTo64_eq_pointsToBytes (s.sp + 144#64), gather_lo,
    pointsTo64_eq_pointsToBytes (s.sp + 152#64), gather_mid]
  rw [succ_ofNat, bne_pc d (j + 1) (by omega) (by omega), tree_lsr64 t hp ht (by omega)]
  refine SepWP.weaken_pre (Entails.of_eq ?_) (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm]) (by simp [wp_norm])
    ?_ (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · rw [split16 (s.sp + 144#64), show s.sp + 144#64 + 8#64 = s.sp + 152#64 from by bv_omega]
    simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  · simp only [wp_norm]
    rw [add_ofNat _ _ (by rw [Nat.succ_mul] at hX; exact hX), Nat.succ_mul]
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KT, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Ht16
