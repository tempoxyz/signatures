/-
mgf1_sha512's loop (0x222fc0 … 0x223080): one iteration (seed‖ctr into a buffer, hash it, append
the digest to `t`) and the loop over all ⌈len/64⌉ counters.
-/
import Harness.Sha2.Mgf1Sha512Tail
open Arm64 ProofLib Harness.MemOps Harness.Alloc

namespace Harness.Sha2.Mgf
open Harness.Sha2.SF Harness.Sha2.C512

arm64_proof_prelude

/-- The first i blocks of the MGF1 stream. -/
def T (seed : List (BitVec 8)) (i : Nat) : List (BitVec 8) :=
  (List.range i).flatMap fun c => Spec.sha512 (seed ++ Spec.toByte c 4)

theorem T_succ (seed : List (BitVec 8)) (i : Nat) :
    T seed (i + 1) = T seed i ++ Spec.sha512 (seed ++ Spec.toByte i 4) := by
  simp only [T, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]

theorem sha512_len (m : List (BitVec 8)) : (Spec.sha512 m).length = 64 := by
  rw [sha512_eq]
  unfold sha512From digest
  generalize hst : foldB _ _ _ = st
  have h8 := hst ▸ foldB_length Spec.SHA512.H0 _ rfl _
  match st, h8 with
  | [a, b, c, d, e, f, g, h], _ => simp [Spec.toByte]

theorem T_length (seed : List (BitVec 8)) : ∀ i, (T seed i).length = 64 * i
  | 0 => rfl
  | i + 1 => by rw [T_succ, List.length_append, T_length seed i, sha512_len]; omega

/-- The loop invariant's memory at 0x222fc0. -/
def LP (sp tptr seedp : BitVec 64) (seed : List (BitVec 8)) (i tcap off : Nat) (F : SepProp) :
    SepProp :=
  (sp ↦₆₄ BitVec.ofNat 64 tcap) ∗ ((sp + 8#64) ↦₆₄ tptr) ∗
    ((sp + 16#64) ↦₆₄ BitVec.ofNat 64 (64 * i)) ∗ (tptr ↦ₛ T seed i) ∗
    memRegion (tptr + BitVec.ofNat 64 (64 * i)) (tcap - 64 * i) ∗ memRegion (sp + 24#64) 24 ∗
    memRegion (sp + 48#64) 64 ∗ (seedp ↦ₛ seed) ∗ (0x2002b0#64 ↦ₛ enc64 Spec.SHA512.H0) ∗
    (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ HeapAt off ∗ stackFrameAt sp 1648 ∗ anyHeap ∗ F

set_option maxHeartbeats 16000000 in
theorem iter (hsf : subroutine_ok Harness.Text.textProg 0x221860#64 sha512FromSpec)
    (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec) (hmc : MemcpyOk)
    (s : State) (seedp tptr : BitVec 64) (seed : List (BitVec 8)) (i tcap len off : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222fc0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 len)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 seed.length)
    (hx21 : s.readReg64 (.gpr 21#5) = seedp)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (64 * i))
    (hx23 : s.readReg64 (.gpr 23#5) = tptr)
    (hx24 : s.readReg64 (.gpr 24#5) = 0x2002b0#64)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 i)
    (hx28 : s.readReg64 (.gpr 28#5) = 1#64)
    (hsl : seed.length < 2 ^ 24) (hlen : len < 2 ^ 20) (hil : 64 * i < len)
    (hcap : 64 * i ≤ tcap) (hc28 : tcap < 2 ^ 28)
    (hfit : off + 3 * seed.length + 2072 + 128 * (i + 1) ≤ 0x1000000)
    (hnext : ∀ (s' : State) (tptr' : BitVec 64) (tcap' off' : Nat),
      s'.pc = (if 64 * (i + 1) < len then 0x222fc0#64 else 0x2230c0#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (64 * (i + 1)) →
      s'.readReg64 (.gpr 23#5) = tptr' →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (i + 1) →
      KeepRegsV [19#5, 20#5, 21#5, 24#5, 26#5, 28#5] s s' →
      64 * (i + 1) ≤ tcap' →
      ((tcap' = tcap ∧ off' ≤ off + 3 * seed.length + 1048) ∨
        (2 * tcap ≤ tcap' ∧ tcap' ≤ 2 * (64 * i + 64) ∧
          off' ≤ off + 3 * seed.length + 1048 + tcap')) →
      SepWP Harness.Text.textProg target s' (LP s.sp tptr' seedp seed (i + 1) tcap' off' F) post) :
    SepWP Harness.Text.textProg target s (LP s.sp tptr seedp seed i tcap off F) post := by
  unfold LP
  rw [show stackFrameAt s.sp 1648 = _ from stackFrameAt_split s.sp 112 1536]
  refine SF.pre_eq ?_ (buf hdr hmc s seedp seed off
    ((s.sp ↦₆₄ BitVec.ofNat 64 tcap) ∗ ((s.sp + 8#64) ↦₆₄ tptr) ∗
      ((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (64 * i)) ∗ (tptr ↦ₛ T seed i) ∗
      memRegion (tptr + BitVec.ofNat 64 (64 * i)) (tcap - 64 * i) ∗
      memRegion (s.sp + 48#64) 64 ∗ (0x2002b0#64 ↦ₛ enc64 Spec.SHA512.H0) ∗
      (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt (s.sp - BitVec.ofNat 64 112) 1536 ∗
      anyHeap ∗ F)
    target post hpc hrun hal hx20 hx21 hx28 hsl (by omega) ?_)
  · ac_rfl
  intro s1 bp off1 e1 e2 e3 e4 e5 e6 hk1 o1 o2
  have h1 : ∀ r, r ∈ [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 26#5, 27#5, 28#5] →
      s1.readReg64 (.gpr r) = s.readReg64 (.gpr r) := hk1.1
  refine SF.pre_eq ?_ (ctr hsf s1 bp seed i off1
    (memRegion (s.sp + 24#64) 24 ∗ (seedp ↦ₛ seed) ∗ anyHeap ∗
      (s.sp ↦₆₄ BitVec.ofNat 64 tcap) ∗ ((s.sp + 8#64) ↦₆₄ tptr) ∗
      ((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (64 * i)) ∗ (tptr ↦ₛ T seed i) ∗
      memRegion (tptr + BitVec.ofNat 64 (64 * i)) (tcap - 64 * i) ∗ anyHeap ∗ F)
    target post e1 e2 e3 e5 e6 (by rw [h1 24#5 (by decide), hx24])
    (by rw [h1 27#5 (by decide), hx27]) (by omega) hsl (by omega) ?_)
  · rw [e4, show stackFrameAt s.sp 1648 = _ from stackFrameAt_split s.sp 112 1536]
    ac_rfl
  intro s2 off2 f1 f2 f3 f4 hk2 p1 p2
  have h2 : ∀ r, r ∈ [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 26#5, 27#5, 28#5] →
      s2.readReg64 (.gpr r) = s1.readReg64 (.gpr r) := hk2.1
  rw [e4]
  refine SF.pre_eq ?_ (tail hdr hmc s2 tptr (T seed i) (Spec.sha512 (seed ++ Spec.toByte i 4)) i
    tcap len off2
    (memRegion (s.sp + 24#64) 24 ∗ (seedp ↦ₛ seed) ∗ (0x2002b0#64 ↦ₛ enc64 Spec.SHA512.H0) ∗
      (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt (s.sp - 112#64) 1536 ∗
      anyHeap ∗ anyHeap ∗ anyHeap ∗ F)
    target post f1 f2 f3 (by rw [h2 22#5 (by decide), h1 22#5 (by decide), hx22])
    (by rw [h2 23#5 (by decide), h1 23#5 (by decide), hx23])
    (by rw [h2 27#5 (by decide), h1 27#5 (by decide), hx27])
    (by rw [h2 19#5 (by decide), h1 19#5 (by decide), hx19])
    (T_length seed i) (sha512_len _) hcap hc28 (by omega) (by omega) (by omega) ?_)
  · rw [f4, e4, show stackFrameAt s.sp 1648 = _ from stackFrameAt_split s.sp 112 1536]
    ac_rfl
  intro s3 tcap' tptr' off3 g1 g2 g3 g4 g5 g6 g7 hk3 hc' hor
  rw [f4, e4] at g4
  refine SepWP.weaken_pre ?_ (hnext s3 tptr' tcap' off3 g1 g2 g3 g4 g5 g7 g6 ?_ hc' ?_)
  · rw [f4, e4]
    unfold LP
    rw [T_succ, show stackFrameAt s.sp 1648 = _ from stackFrameAt_split s.sp 112 1536]
    refine ent1 (by sep_focus) (pointsToBytes_entails_memRegion (s.sp + 48#64)
      (Spec.sha512 (seed ++ Spec.toByte i 4))) ?_
    rw [sha512_len]
    refine ent2 (A := anyHeap) (B := anyHeap) (by sep_focus) (entails_anyHeap _) ?_
    refine ent2 (A := anyHeap) (B := anyHeap) (by sep_focus) (entails_anyHeap _) ?_
    refine ent2 (A := anyHeap) (B := anyHeap) (by sep_focus) (entails_anyHeap _) ?_
    sep_entail
  · exact KeepRegsV.trans (KeepRegsV.mono (by decide) hk1)
      (KeepRegsV.trans (KeepRegsV.mono (by decide) hk2) (KeepRegsV.mono (by decide) hk3))
  · rcases hor with ⟨ha, hb⟩ | ⟨_, ha, hb, hc⟩
    · exact Or.inl ⟨ha, by omega⟩
    · exact Or.inr ⟨ha, hb, by omega⟩

theorem loop (hsf : subroutine_ok Harness.Text.textProg 0x221860#64 sha512FromSpec)
    (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec) (hmc : MemcpyOk)
    (s0 : State) (seedp : BitVec 64) (seed : List (BitVec 8)) (len off0 : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hx19 : s0.readReg64 (.gpr 19#5) = BitVec.ofNat 64 len)
    (hx20 : s0.readReg64 (.gpr 20#5) = BitVec.ofNat 64 seed.length)
    (hx21 : s0.readReg64 (.gpr 21#5) = seedp)
    (hx24 : s0.readReg64 (.gpr 24#5) = 0x2002b0#64)
    (hx28 : s0.readReg64 (.gpr 28#5) = 1#64)
    (hsl : seed.length < 2 ^ 24) (hlen : len < 2 ^ 20)
    (hbud : off0 + ((len + 63) / 64) * (3 * seed.length + 1432) + len + 4096 ≤ 0x1000000)
    (hfin : ∀ (s' : State) (tptr : BitVec 64) (tcap off' : Nat),
      s'.pc = 0x2230c0#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s0.sp →
      s'.readReg64 (.gpr 23#5) = tptr →
      KeepRegsV [19#5, 20#5, 21#5, 24#5, 26#5, 28#5] s0 s' →
      64 * ((len + 63) / 64) ≤ tcap → tcap ≤ 128 * ((len + 63) / 64) →
      off' ≤ off0 + ((len + 63) / 64) * (3 * seed.length + 1048) + 2 * tcap →
      SepWP Harness.Text.textProg target s'
        (LP s0.sp tptr seedp seed ((len + 63) / 64) tcap off' F) post) :
    ∀ (k i : Nat) (s : State) (tptr : BitVec 64) (tcap off : Nat),
      i + k = (len + 63) / 64 → 64 * i < len →
      s.pc = 0x222fc0#64 → s.status = .Running → s.spAligned = true → s.sp = s0.sp →
      s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (64 * i) →
      s.readReg64 (.gpr 23#5) = tptr →
      s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 i →
      KeepRegsV [19#5, 20#5, 21#5, 24#5, 26#5, 28#5] s0 s →
      64 * i ≤ tcap → tcap ≤ 128 * i →
      off ≤ off0 + i * (3 * seed.length + 1048) + 2 * tcap →
      SepWP Harness.Text.textProg target s (LP s0.sp tptr seedp seed i tcap off F) post := by
  intro k
  induction k with
  | zero => intro i s tptr tcap off hk hi; omega
  | succ k ih =>
    intro i s tptr tcap off hk hi hpc hrun hal hsp h22 h23 h27 hkr hc1 hc2 ho
    have hr : ∀ r, r ∈ [19#5, 20#5, 21#5, 24#5, 26#5, 28#5] →
        s.readReg64 (.gpr r) = s0.readReg64 (.gpr r) := hkr.1
    have hA : (i + 1) * (3 * seed.length + 1432) ≤ ((len + 63) / 64) * (3 * seed.length + 1432) :=
      Nat.mul_le_mul_right _ (by omega)
    have hB : (i + 1) * (3 * seed.length + 1432) =
        i * (3 * seed.length + 1048) + 3 * seed.length + 1048 + 384 * i + 384 := by
      rw [Nat.add_mul, Nat.one_mul, show 3 * seed.length + 1432 = (3 * seed.length + 1048) + 384
        by omega, Nat.mul_add]; omega
    have hC : (i + 1) * (3 * seed.length + 1048) = i * (3 * seed.length + 1048) +
        (3 * seed.length + 1048) := by rw [Nat.add_mul, Nat.one_mul]
    rw [← hsp]
    refine iter hsf hdr hmc s seedp tptr seed i tcap len off F target post hpc hrun hal
      (by rw [hr 19#5 (by decide), hx19]) (by rw [hr 20#5 (by decide), hx20])
      (by rw [hr 21#5 (by decide), hx21]) h22 h23 (by rw [hr 24#5 (by decide), hx24]) h27
      (by rw [hr 28#5 (by decide), hx28]) hsl hlen hi hc1 (by omega) (by omega) ?_
    intro s' tptr' tcap' off' g1 g2 g3 g4 g5 g6 g7 hk' hc' hor
    rw [hsp]
    have hk2 := KeepRegsV.trans hkr hk'
    by_cases hl : 64 * (i + 1) < len
    · rw [ite_eq_left hl] at g1
      refine ih (i + 1) s' tptr' tcap' off' (by omega) hl g1 g2 g3 (by rw [g4, hsp]) g5 g6 g7 hk2
        hc' ?_ ?_
      · rcases hor with ⟨ha, _⟩ | ⟨_, ha, _⟩ <;> omega
      · rcases hor with ⟨ha, hb⟩ | ⟨ha, _, hb⟩ <;> omega
    · rw [ite_eq_right hl] at g1
      have hn : i + 1 = (len + 63) / 64 := by omega
      rw [hn]
      refine hfin s' tptr' tcap' off' g1 g2 g3 (by rw [g4, hsp]) g6 hk2 (by omega) ?_ ?_
      · rcases hor with ⟨ha, _⟩ | ⟨_, ha, _⟩ <;> omega
      · rw [← hn]; rcases hor with ⟨ha, hb⟩ | ⟨ha, _, hb⟩ <;> omega

end Harness.Sha2.Mgf
