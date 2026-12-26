/-
The outer loop of `chain_blocks_portable::<16>`: block `i` of the block list, and the two counter
cells, carved out and merged back.
-/
import Harness.Sha2.Chain16OBlk
import Harness.Sha2.SchedOk
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.Chain16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16

arm64_proof_prelude

theorem shl_ofNat (i k : Nat) : BitVec.ofNat 64 i <<< k = BitVec.ofNat 64 (2 ^ k * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

theorem enc32_one (p : BitVec 64) (w : BitVec 32) : (p ↦ᵣ enc32 [w]) = (p ↦₃₂ᵣ w) := by
  rw [pointsTo32RO_eq_pointsToBytesRO]
  simp [enc32]

theorem carve (p : BitVec 64) (L : List (BitVec 32)) (i : Nat) (hi : i < L.length) :
    (p ↦ᵣ enc32 L) = ((p ↦ᵣ enc32 (L.take i)) ∗ ((p + BitVec.ofNat 64 i <<< 2) ↦₃₂ᵣ L.getD i 0#32) ∗
      ((p + BitVec.ofNat 64 (4 * (i + 1))) ↦ᵣ enc32 (L.drop (i + 1)))) := by
  have hL : L = L.take i ++ [L.getD i 0#32] ++ L.drop (i + 1) := by
    have hg : L.getD i 0#32 = L[i] := by simp [hi]
    rw [hg, List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hi,
      List.take_append_drop]
  conv => lhs; rw [hL]
  have ht : (L.take i).length = i := List.length_take_of_le (by omega)
  rw [enc32_append, enc32_append, pointsToBytesRO_append, pointsToBytesRO_append]
  simp only [List.length_append, enc32_length, ht, List.length_singleton]
  rw [enc32_one, shl_ofNat, sepConj_assoc]
  congr 3

theorem cstep_length (st : List (BitVec 32)) (B : List (BitVec 8)) (t : Nat) (hB : B.length = 64) :
    (cstep st B t).length = 64 := by
  have ht : ∀ B', (trunc16 (Spec.SHA256.compress st B')).length = 16 :=
    fun B' => trunc16_length _ (Kg16.compress_length _ _)
  simp [cstep, hB, ht, toByte_length]

theorem citer_length (st : List (BitVec 32)) (B : List (BitVec 8)) (s e : Nat) (hB : B.length = 64) :
    (citer st B s e).length = 64 := by
  unfold citer
  generalize List.range (e - s) = l
  induction l generalizing B with
  | nil => exact hB
  | cons j l ih => exact ih _ (cstep_length _ _ _ hB)

theorem blockAt_length (bs : List (BitVec 8)) (i : Nat) (h : 64 * (i + 1) ≤ bs.length) :
    (Spec.SHA256.blockAt bs i).length = 64 := by
  simp [Spec.SHA256.blockAt]; omega

theorem chainOut_succ (st : List (BitVec 32)) (bs : List (BitVec 8)) (sL eL : List (BitVec 32)) (i : Nat) :
    chainOut st bs sL eL (i + 1) = chainOut st bs sL eL i ++
      citer st (Spec.SHA256.blockAt bs i) (sL.getD i 0#32).toNat (eL.getD i 0#32).toNat := by
  simp only [chainOut, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem chainOut_length (st : List (BitVec 32)) (bs : List (BitVec 8)) (sL eL : List (BitVec 32)) :
    ∀ i, 64 * i ≤ bs.length → (chainOut st bs sL eL i).length = 64 * i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro h
    rw [chainOut_succ, List.length_append, ih (by omega)]
    rw [citer_length _ _ _ _ (blockAt_length bs i h)]
    omega

theorem drop_block (bs : List (BitVec 8)) (i : Nat) :
    bs.drop (64 * i) = Spec.SHA256.blockAt bs i ++ bs.drop (64 * (i + 1)) := by
  rw [Spec.SHA256.blockAt, show 64 * (i + 1) = 64 * i + 64 by omega, ← List.drop_drop, List.take_append_drop]

theorem bsplit (st : List (BitVec 32)) (bp : BitVec 64) (bs : List (BitVec 8)) (sL eL : List (BitVec 32))
    (i : Nat) (h : 64 * (i + 1) ≤ bs.length) :
    (bp ↦ₛ (chainOut st bs sL eL i ++ bs.drop (64 * i))) =
      ((bp ↦ₛ chainOut st bs sL eL i) ∗ ((bp + BitVec.ofNat 64 i <<< 6) ↦ₛ Spec.SHA256.blockAt bs i) ∗
        ((bp + BitVec.ofNat 64 (64 * (i + 1))) ↦ₛ bs.drop (64 * (i + 1)))) := by
  rw [drop_block, pointsToBytes_append, pointsToBytes_append, chainOut_length _ _ _ _ _ (by omega),
    blockAt_length _ _ h, shl_ofNat, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 4
  all_goals omega

theorem bmerge (st : List (BitVec 32)) (bp : BitVec 64) (bs : List (BitVec 8)) (sL eL : List (BitVec 32))
    (i : Nat) (h : 64 * (i + 1) ≤ bs.length) :
    ((bp ↦ₛ chainOut st bs sL eL i) ∗
      ((bp + BitVec.ofNat 64 i <<< 6) ↦ₛ citer st (Spec.SHA256.blockAt bs i) (sL.getD i 0#32).toNat
        (eL.getD i 0#32).toNat) ∗
      ((bp + BitVec.ofNat 64 (64 * (i + 1))) ↦ₛ bs.drop (64 * (i + 1)))) =
    (bp ↦ₛ (chainOut st bs sL eL (i + 1) ++ bs.drop (64 * (i + 1)))) := by
  rw [chainOut_succ, List.append_assoc, pointsToBytes_append, pointsToBytes_append, chainOut_length _ _ _ _ _ (by omega),
    citer_length _ _ _ _ (blockAt_length _ _ h), shl_ofNat]
  have e1 : bp + BitVec.ofNat 64 (64 * i) + 64#64 = bp + BitVec.ofNat 64 (64 * (i + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  rw [e1, show (2:Nat) ^ 6 * i = 64 * i by omega]

/-- `BMem` without the two counter cells. -/
def CMem (sp0 bp c3 c5 n : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 k8c k5c k2c8 k2cc : BitVec 32)
    (k20 k28 k60 k68 k70 k78 ka0 ka8 kb0 kb8 k90 k98 : BitVec 64) : SepProp :=
  ((sp0 + 0x8c#64) ↦₃₂ k8c) ∗
  ((sp0 + 0x20#64) ↦₆₄ k20) ∗ ((sp0 + 0x28#64) ↦₆₄ k28) ∗ ((sp0 + 0x5c#64) ↦₃₂ k5c) ∗
  ((sp0 + 0x60#64) ↦₆₄ k60) ∗ ((sp0 + 0x68#64) ↦₆₄ k68) ∗ ((sp0 + 0x70#64) ↦₆₄ k70) ∗
  ((sp0 + 0x78#64) ↦₆₄ k78) ∗ ((sp0 + 0xa0#64) ↦₆₄ ka0) ∗ ((sp0 + 0xa8#64) ↦₆₄ ka8) ∗
  ((sp0 + 0xb0#64) ↦₆₄ kb0) ∗ ((sp0 + 0xb8#64) ↦₆₄ kb8) ∗
  memRegion (sp0 + 0xc0#64) 256 ∗ memRegion (sp0 + 0x1c0#64) 256 ∗
  ((sp0 + 0x90#64) ↦₆₄ k90) ∗ ((sp0 + 0x98#64) ↦₆₄ k98) ∗ ((sp0 + 0x2c8#64) ↦₃₂ k2c8) ∗
  ((sp0 + 0x2cc#64) ↦₃₂ k2cc) ∗
  ((sp0 + 0x3c#64) ↦₃₂ w1) ∗ ((sp0 + 0x40#64) ↦₃₂ w2) ∗ ((sp0 + 0x44#64) ↦₃₂ w3) ∗
  ((sp0 + 0x48#64) ↦₃₂ w0) ∗ ((sp0 + 0x4c#64) ↦₃₂ w7) ∗ ((sp0 + 0x50#64) ↦₃₂ w6) ∗
  ((sp0 + 0x54#64) ↦₃₂ w5) ∗ ((sp0 + 0x58#64) ↦₃₂ w4) ∗ KTab ∗
  ((sp0 + 0x8#64) ↦₆₄ bp) ∗ ((sp0 + 0x10#64) ↦₆₄ c3) ∗ ((sp0 + 0x18#64) ↦₆₄ c5) ∗
  ((sp0 + 0x30#64) ↦₆₄ n)

theorem KeepRegs8.trans {rs : List (BitVec 5)} {a b c : State} (h1 : KeepRegs8 rs a b)
    (h2 : KeepRegs8 rs b c) : KeepRegs8 rs a c :=
  ⟨fun r hr => (h2.1 r hr).trans (h1.1 r hr), h2.2.trans h1.2⟩

theorem ofNat_add1 (i : Nat) : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]

set_option maxHeartbeats 16000000 in
theorem oloop (hms : MemsetOk) (hmc : MemcpyOk) (sp0 bp c3 c5 : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32)
    (bs : List (BitVec 8)) (sL eL : List (BitVec 32)) (n : Nat) (hbs : bs.length = 64 * n)
    (hsl : n ≤ sL.length) (hel : n ≤ eL.length) (hn : n < 2 ^ 32) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop) :
    ∀ (k i : Nat) (s : State) (j8c j5c j2c8 j2cc : BitVec 32) (j20 j28 j60 j68 j70 j78 ja0 ja8 jb0 jb8 j90 j98 : BitVec 64), i + k + 1 = n →
      s.pc = 0x218748#64 → s.status = .Running → s.spAligned = true → s.sp = sp0 →
      s.readReg64 (.gpr 11#5) = bp → s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 i →
      s.readReg64 (.gpr 3#5) = c3 → s.readReg64 (.gpr 5#5) = c5 →
      s.readReg64 (.gpr 24#5) = sp0 + 0x1c0#64 → s.readReg64 (.gpr 20#5) = sp0 + 0xc0#64 →
      s.readReg64 (.gpr 23#5) = 0x200708#64 →
      (∀ (s' : State) (k8c k5c k2c8 k2cc : BitVec 32) (k20 k28 k60 k68 k70 k78 ka0 ka8 kb0 kb8 k90 k98 : BitVec 64),
        s'.pc = 0x218bec#64 → s'.status = .Running → s'.spAligned = true → s'.sp = sp0 →
        KeepRegs8 [20#5, 23#5, 24#5] s s' →
        SepWP Harness.Text.textProg target s'
          (CMem sp0 bp c3 c5 (BitVec.ofNat 64 n) w0 w1 w2 w3 w4 w5 w6 w7 k8c k5c k2c8 k2cc k20 k28 k60 k68 k70 k78 ka0 ka8 kb0 kb8 k90 k98 ∗ (c3 ↦ᵣ enc32 sL) ∗
           (c5 ↦ᵣ enc32 eL) ∗ (bp ↦ₛ chainOut [w0, w1, w2, w3, w4, w5, w6, w7] bs sL eL n) ∗ F) post) →
      SepWP Harness.Text.textProg target s
        (CMem sp0 bp c3 c5 (BitVec.ofNat 64 n) w0 w1 w2 w3 w4 w5 w6 w7 j8c j5c j2c8 j2cc j20 j28 j60 j68 j70 j78 ja0 ja8 jb0 jb8 j90 j98 ∗ (c3 ↦ᵣ enc32 sL) ∗
         (c5 ↦ᵣ enc32 eL) ∗ (bp ↦ₛ (chainOut [w0, w1, w2, w3, w4, w5, w6, w7] bs sL eL i ++ bs.drop (64 * i))) ∗ F) post := by
  intro k
  induction k with
  | zero =>
    intro i s j8c j5c j2c8 j2cc j20 j28 j60 j68 j70 j78 ja0 ja8 jb0 jb8 j90 j98 hik hpc hrun hal hsp hx11 hx1 hx3 hx5 hx24 hx20 hx23 hk
    have hn1 : n = i + 1 := by omega
    subst hn1
    rw [carve c3 sL i (by omega), carve c5 eL i (by omega), bsplit _ bp bs sL eL i (by omega)]
    refine Sched.pre_eq (Eq.symm (by unfold BMem CMem; sep_frame)) (oblock hms hmc s sp0 bp
      (BitVec.ofNat 64 i) c3 c5 (bp + BitVec.ofNat 64 i <<< 6) (BitVec.ofNat 64 (i + 1))
      (Spec.SHA256.blockAt bs i) (blockAt_length _ _ (by omega)) (sL.getD i 0#32) (eL.getD i 0#32)
      w0 w1 w2 w3 w4 w5 w6 w7 j8c j5c j2c8 j2cc j20 j28 j60 j68 j70 j78 ja0 ja8 jb0 jb8 j90 j98 _ target post hpc hrun hal hsp hx11 hx1 hx3 hx5 rfl
      hx24 hx20 hx23 ?_)
    intro s' k8c k5c k2c8 k2cc k20 k28 k60 k68 k70 k78 ka0 ka8 kb0 kb8 k90 k98 hpc' hrun' hal' hsp' hx1' hx3' hx5' hx11' hkr
    rw [ofNat_add1, if_pos rfl] at hpc'
    have hdrop : bs.drop (64 * (i + 1)) = [] := List.drop_eq_nil_of_le (by omega)
    refine Sched.pre_eq ?_ (hk s' k8c k5c k2c8 k2cc k20 k28 k60 k68 k70 k78 ka0 ka8 kb0 kb8 k90 k98 hpc' hrun' hal' hsp' hkr)
    rw [carve c3 sL i (by omega), carve c5 eL i (by omega), ← List.append_nil (chainOut _ bs sL eL (i + 1)),
      ← hdrop, ← bmerge _ bp bs sL eL i (by omega)]
    unfold BMem CMem
    sep_frame
  | succ k ih =>
    intro i s j8c j5c j2c8 j2cc j20 j28 j60 j68 j70 j78 ja0 ja8 jb0 jb8 j90 j98 hik hpc hrun hal hsp hx11 hx1 hx3 hx5 hx24 hx20 hx23 hk
    rw [carve c3 sL i (by omega), carve c5 eL i (by omega), bsplit _ bp bs sL eL i (by omega)]
    refine Sched.pre_eq (Eq.symm (by unfold BMem CMem; sep_frame)) (oblock hms hmc s sp0 bp
      (BitVec.ofNat 64 i) c3 c5 (bp + BitVec.ofNat 64 i <<< 6) (BitVec.ofNat 64 n)
      (Spec.SHA256.blockAt bs i) (blockAt_length _ _ (by omega)) (sL.getD i 0#32) (eL.getD i 0#32)
      w0 w1 w2 w3 w4 w5 w6 w7 j8c j5c j2c8 j2cc j20 j28 j60 j68 j70 j78 ja0 ja8 jb0 jb8 j90 j98 _ target post hpc hrun hal hsp hx11 hx1 hx3 hx5 rfl
      hx24 hx20 hx23 ?_)
    intro s' k8c k5c k2c8 k2cc k20 k28 k60 k68 k70 k78 ka0 ka8 kb0 kb8 k90 k98 hpc' hrun' hal' hsp' hx1' hx3' hx5' hx11' hkr
    have hne : BitVec.ofNat 64 (i + 1) ≠ BitVec.ofNat 64 n := by
      intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    rw [ofNat_add1, if_neg hne] at hpc'
    rw [ofNat_add1] at hx1'
    refine Sched.pre_eq ?_ (ih (i + 1) s' k8c k5c k2c8 k2cc k20 k28 k60 k68 k70 k78 ka0 ka8 kb0 kb8 k90 k98 (by omega) hpc' hrun' hal' hsp' hx11' hx1' hx3' hx5'
      (by rw [hkr.1 24#5 (by simp), hx24]) (by rw [hkr.1 20#5 (by simp), hx20])
      (by rw [hkr.1 23#5 (by simp), hx23])
      (fun s'' k8c_ k5c_ k2c8_ k2cc_ k20_ k28_ k60_ k68_ k70_ k78_ ka0_ ka8_ kb0_ kb8_ k90_ k98_ h1 h2 h3 h4 h5 =>
        hk s'' k8c_ k5c_ k2c8_ k2cc_ k20_ k28_ k60_ k68_ k70_ k78_ ka0_ ka8_ kb0_ kb8_ k90_ k98_ h1 h2 h3 h4 (hkr.trans h5)))
    rw [carve c3 sL i (by omega), carve c5 eL i (by omega), ← bmerge _ bp bs sL eL i (by omega)]
    unfold BMem CMem
    sep_frame

end Harness.Sha2.Chain16
