/-
`fors_pk_from_sig::<24>`'s inlined `base_2b` loop (`0x22e1d8`): the `k` digits of the digest, as
`Spec.base2bGo`, pushed into the `Vec<u32>`.
-/
import Harness.Shake.Fpk24Push
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps

namespace Harness.Shake.Fpk24

arm64_proof_prelude

/-- What one fill leaves: at least `b` bits, fewer than `b + 8`, every byte read adding 8. -/
theorem fill_spec (x : List (BitVec 8)) (b : Nat) (m : Nat) :
    ∀ inp bits total, b - bits ≤ m → bits < b + 8 →
      b ≤ (Spec.base2bFill x b inp bits total).2.1 ∧
      (Spec.base2bFill x b inp bits total).2.1 < b + 8 ∧
      8 * (Spec.base2bFill x b inp bits total).1 + bits =
        8 * inp + (Spec.base2bFill x b inp bits total).2.1 := by
  induction m with
  | zero =>
    intro inp bits total hm hb
    rw [fill_done x b inp bits total (by omega)]; simp only
    exact ⟨by omega, hb, trivial⟩
  | succ m ih =>
    intro inp bits total hm hb
    by_cases h : bits < b
    · rw [fill_eq x b inp bits total h]
      have := ih (inp + 1) (bits + 8) (total * 256 + x[inp]!.toNat) (by omega) (by omega)
      omega
    · rw [fill_done x b inp bits total h]; simp only
      exact ⟨by omega, hb, trivial⟩

theorem go_succ (x : List (BitVec 8)) (b out inp bits total : Nat) :
    Spec.base2bGo x b (out + 1) inp bits total =
      (((Spec.base2bFill x b inp bits total).2.2 >>> ((Spec.base2bFill x b inp bits total).2.1 - b))
          % 2 ^ b) ::
        Spec.base2bGo x b out (Spec.base2bFill x b inp bits total).1
          ((Spec.base2bFill x b inp bits total).2.1 - b) (Spec.base2bFill x b inp bits total).2.2 := by
  rw [Spec.base2bGo]

/-- What the `base_2b` loop leaves alone. -/
abbrev K_l (s0 s : State) : Prop := KeepRegs [19#5, 23#5, 24#5, 25#5, 26#5, 27#5] s0 s

theorem mem_h_l : ∀ r ∈ [19#5, 23#5, 24#5, 25#5, 26#5, 27#5],
    r ∈ [8#5, 19#5, 20#5, 23#5, 24#5, 25#5, 26#5, 27#5] := by
  intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with h | h | h | h | h | h <;> simp [h]

theorem mem_e_l : ∀ r ∈ [19#5, 23#5, 24#5, 25#5, 26#5, 27#5],
    r ∈ [19#5, 21#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] := by
  intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with h | h | h | h | h | h <;> simp [h]

open Harness.Alloc in
set_option maxHeartbeats 16000000 in
/-- The `base_2b` loop from its header `0x22e1d8`, `r` digits still to produce. -/
theorem b2b_loop (hgo : subroutine_ok Harness.Text.textProg 0x216818#64 growOneSpec)
    (md : BitVec 64) (bytes : List (BitVec 8)) (a k off0 : Nat) (ha : a < 24) (ha0 : 0 < a)
    (hbl : bytes.length < 2 ^ 32) (hk : k < 2 ^ 20) (hheap : off0 + 20 * k + 20 ≤ 0x1000000)
    (hL : (a * k + 7) / 8 ≤ bytes.length) (r : Nat) :
    ∀ (ds : List Nat) (inp bits total : Nat) (s : State) (ptr w0 : BitVec 64) (cap g off : Nat)
      (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    ds.length + r = k → 0 < r → VecOk ptr ds.length cap off0 g off → bits < a + 8 →
    8 * inp = a * ds.length + bits →
    s.pc = 0x22e1d8#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 8#5) = ptr →
    s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 ds.length →
    s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 inp →
    s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 bits →
    s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a →
    s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 bytes.length →
    s.readReg64 (.gpr 26#5) = md →
    s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (total % 2 ^ 32) →
    s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (2 ^ a - 1) →
    s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 k →
    (∀ (s' : State) (ptr' : BitVec 64) (cap' g' off' : Nat),
      VecOk ptr' k cap' off0 g' off' →
      s'.pc = 0x22e21c#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = ptr' → K_l s s' →
      SepWP Harness.Text.textProg target s'
        (VecMem s.sp ptr' (ds ++ Spec.base2bGo bytes a r inp bits total) cap' off0 g' off' ∗
          ((s.sp + 616#64) ↦₆₄ BitVec.ofNat 64 k) ∗
          stackFrameAt s.sp 112 ∗ (md ↦ₛ bytes) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (VecMem s.sp ptr ds cap off0 g off ∗ ((s.sp + 616#64) ↦₆₄ w0) ∗ stackFrameAt s.sp 112 ∗ (md ↦ₛ bytes) ∗ F) post := by
  induction r with
  | zero => intro ds inp bits total s ptr w0 cap g off F target post hr h0; omega
  | succ r ih =>
    intro ds inp bits total s ptr w0 cap g off F target post hr _ hok hbits hinv hpc hrun hal
      hx8 hx20 hx21 hx22 hx23 hx25 hx26 hx28 hx29 hxk hnext
    rw [go_succ] at hnext
    have hA : a * ds.length + a ≤ a * k := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left a (by omega)
    have hP : 8 * ((a * k + 7) / 8) ≤ a * k + 7 := Nat.mul_div_le _ _
    refine sepWP_of_pre_eq ?_ (fill_hdr md bytes a ha hbl inp bits total s
      (VecMem s.sp ptr ds cap off0 g off ∗ ((s.sp + 616#64) ↦₆₄ w0) ∗ stackFrameAt s.sp 112 ∗ F)
      target post hbits (by omega) hpc hrun hal hx21 hx22 hx23 hx25 hx26 hx28 ?_)
    · ac_rfl
    intro s1 hpc1 hrun1 hal1 hsp1 h21 h22 h27 hk1
    obtain ⟨hab, hb8, hfe⟩ := fill_spec bytes a (a - bits) inp bits total (Nat.le_refl _) hbits
    refine sepWP_of_pre_eq ?_ (emit hgo s1 ptr w0 ds cap off0 g off a
      (Spec.base2bFill bytes a inp bits total).2.1 (Spec.base2bFill bytes a inp bits total).2.2 k
      ha hab hb8 hok (by omega) hk hheap ((md ↦ₛ bytes) ∗ F) target post hpc1 hrun1 hal1
      (by rw [hk1.1 8#5 (by simp), hx8]) (by rw [hk1.1 20#5 (by simp), hx20]) h22
      (by rw [hk1.1 23#5 (by simp), hx23]) h27
      (by rw [show s1.readReg64 (.gpr 29#5) = s.readReg64 (.gpr 29#5) from by simpa [wp_norm] using hk1.2.1, hx29])
      (by rw [hk1.1 27#5 (by simp), hxk]) ?_)
    · rw [hsp1]; ac_rfl
    intro s2 ptr' cap' g' off' hok' hpc2 hrun2 hal2 hsp2 h8 h20 h22' hk2
    have hk12 : K_l s s2 := (KeepRegs.mono mem_h_l hk1).trans (KeepRegs.mono mem_e_l hk2)
    by_cases hlast : ds.length + 1 = k
    · rw [if_pos hlast] at hpc2
      have hr0 : r = 0 := by omega
      subst hr0 hlast
      refine sepWP_of_pre_eq ?_ (hnext s2 ptr' cap' g' off' hok' hpc2 hrun2
        hal2 (hsp2.trans hsp1) h8 hk12)
      rw [hsp1]; simp only [Spec.base2bGo]
    · rw [if_neg hlast] at hpc2
      refine sepWP_of_pre_eq ?_ (ih (ds ++ [((Spec.base2bFill bytes a inp bits total).2.2 >>>
          ((Spec.base2bFill bytes a inp bits total).2.1 - a)) % 2 ^ a])
        (Spec.base2bFill bytes a inp bits total).1 ((Spec.base2bFill bytes a inp bits total).2.1 - a)
        (Spec.base2bFill bytes a inp bits total).2.2 s2 ptr' (BitVec.ofNat 64 (ds.length + 1))
        cap' g' off' F target post (by simp; omega) (by omega) (by simpa using hok') (by omega)
        (by rw [List.length_append, List.length_singleton, Nat.mul_succ]; omega)
        hpc2 hrun2 hal2 h8 (by simpa using h20)
        (by rw [hk2.1 21#5 (by simp), h21]) h22'
        (by rw [hk2.1 23#5 (by simp), hk1.1 23#5 (by simp), hx23])
        (by rw [hk2.1 25#5 (by simp), hk1.1 25#5 (by simp), hx25])
        (by rw [hk2.1 26#5 (by simp), hk1.1 26#5 (by simp), hx26])
        (by rw [hk2.1 28#5 (by simp), h27])
        (by rw [show s2.readReg64 (.gpr 29#5) = s.readReg64 (.gpr 29#5) from by simpa [wp_norm] using (hk12.2.1 : _)]; exact hx29)
        (by rw [hk2.1 27#5 (by simp), hk1.1 27#5 (by simp), hxk]) ?_)
      · rw [hsp2, hsp1]; try simp only [List.length_append, List.length_singleton]
      · intro s' ptr'' cap'' g'' off'' hok'' hpc' hrun' hal' hsp' h8' hk'
        refine sepWP_of_pre_eq ?_ (hnext s' ptr'' cap'' g'' off'' hok'' hpc' hrun' hal'
          (hsp'.trans (hsp2.trans hsp1)) h8' (hk12.trans hk'))
        rw [hsp2, hsp1]; try simp only [List.append_assoc, List.singleton_append]
