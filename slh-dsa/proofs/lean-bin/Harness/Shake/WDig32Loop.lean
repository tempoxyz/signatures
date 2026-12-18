/-
`wots_digits::<32>`'s first loop (`0x226070`): the 64 base-16 digits of the 32-byte message, two
per byte, pushed into the `Vec<u32>` at `sp + 0x18`.
-/
import Harness.Shake.WDig32Push
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.WDig

namespace Harness.Shake.WDig32

arm64_proof_prelude

/-- What the fill leaves alone. -/
abbrev K_f (s0 s : State) : Prop :=
  KeepRegs [8#5, 19#5, 20#5, 21#5, 25#5, 26#5, 27#5, 28#5] s0 s

set_option maxHeartbeats 16000000 in
/-- `0x226070` with no bits left: read byte `i` into `total`, then on to the push. -/
theorem fill (s : State) (msgp : BitVec 64) (msg : List (BitVec 8)) (i t : Nat)
    (hl : msg.length = 32) (hi : i < 32) (ht : t < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x226070#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 i)
    (hx21 : s.readReg64 (.gpr 20#5) = msgp)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 0)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 t)
    (hnext : ∀ s' : State, s'.pc = 0x226044#64 →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (i + 1) →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 8 →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 ((t * 256 + msg[i].toNat) % 2 ^ 32) →
      K_f s s' →
      SepWP Harness.Text.textProg target s' ((msgp ↦ₛ msg) ∗ F) post) :
    SepWP Harness.Text.textProg target s ((msgp ↦ₛ msg) ∗ F) post := by
  have hcode := wdig32_hasCode
  have hult : (31#64).ult (BitVec.ofNat 64 i) = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  wp_sym_steps 4
  try simp only [hult, Bool.false_eq_true, ite_false]
  rw [pointsToBytes_focus msgp msg i 1 (by omega)]
  have hsl : ProofLib.ByteSlice.slice msg i 1 = [msg[i]] := by
    unfold ProofLib.ByteSlice.slice; rw [List.drop_eq_getElem_cons (by omega)]; rfl
  rw [hsl, pointsToBytes_singleton]
  wp_sym_steps 1
  rw [← pointsToBytes_singleton, ← hsl, ← pointsToBytes_focus msgp msg i 1 (by omega)]
  wp_sym_steps 4
  rw [orr8 _ t ht]
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, add1]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

/-- What one byte leaves alone. -/
abbrev K_b (s0 s : State) : Prop := KeepRegs [19#5, 20#5, 25#5, 26#5, 27#5, 28#5] s0 s

open Harness.Alloc in
set_option maxHeartbeats 32000000 in
/-- One byte: read it, push its high then its low nibble. -/
theorem byte (hgo : subroutine_ok Harness.Text.textProg 0x216818#64 growOneSpec)
    (s : State) (msgp ptr w0 : BitVec 64) (msg : List (BitVec 8)) (ds : List Nat)
    (i t cap off0 g off : Nat)
    (hl : msg.length = 32) (hi : i < 32) (ht : t < 2 ^ 32) (hds : ds.length = 2 * i)
    (hok : VecB ptr ds.length cap off0 g off) (hheap : off0 + 1300 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x226070#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = ptr)
    (hx20 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 i)
    (hx21 : s.readReg64 (.gpr 20#5) = msgp)
    (hx22 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 ds.length)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 0)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 t)
    (hnext : ∀ (s' : State) (ptr' : BitVec 64) (cap' g' off' : Nat),
      VecB ptr' (ds.length + 2) cap' off0 g' off' →
      s'.pc = (if i + 1 = 32 then 0x2260a4#64 else 0x226070#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = ptr' →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (i + 1) →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (ds.length + 2) →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 ((t * 256 + msg[i].toNat) % 2 ^ 32) →
      K_b s s' →
      SepWP Harness.Text.textProg target s'
        (VM (s.sp + 24#64) ptr' (ds ++ [msg[i].toNat / 16, msg[i].toNat % 16]) cap' off0 g' off' ∗
          ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 (ds.length + 2)) ∗ stackFrameAt s.sp 112 ∗
          (msgp ↦ₛ msg) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VM (s.sp + 24#64) ptr ds cap off0 g off ∗ ((s.sp + 40#64) ↦₆₄ w0) ∗
        stackFrameAt s.sp 112 ∗ (msgp ↦ₛ msg) ∗ F) post := by
  have hcode := wdig32_hasCode
  have hb := msg[i].isLt
  refine sepWP_of_pre_eq ?_ (fill s msgp msg i t hl hi ht
    (VM (s.sp + 24#64) ptr ds cap off0 g off ∗ ((s.sp + 40#64) ↦₆₄ w0) ∗ stackFrameAt s.sp 112 ∗ F)
    target post hpc hrun hal hx20 hx21 hx23 hx24 ?_)
  · ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 h20 h23 h24 hk1
  refine sepWP_of_pre_eq ?_ (emit hgo s1 ptr w0 ds cap off0 g off 8 _ (by omega) (by omega)
    (Nat.mod_lt _ (by decide)) hok (by omega) hheap ((msgp ↦ₛ msg) ∗ F) target post hpc1 hrun1 hal1
    (by rw [hk1.1 8#5 (by simp), hx8]) (by rw [hk1.1 21#5 (by simp), hx22]) h23 h24 ?_)
  · rw [hsp1]; ac_rfl
  intro s2 ptr2 cap2 g2 off2 hok2 hpc2 hrun2 hal2 hsp2 h8 h22 h23' hk2
  simp only [show ds.length + 1 ≠ 64 by omega, ↓reduceIte] at hpc2
  wp_sym_steps 2
  refine sepWP_of_pre_eq ?_ (emit hgo _ ptr2 (BitVec.ofNat 64 (ds.length + 1)) (ds ++ [msg[i].toNat / 16])
    cap2 off0 g2 off2 4 ((t * 256 + msg[i].toNat) % 2 ^ 32) (by omega) (by omega) (Nat.mod_lt _ (by decide)) (by simpa using hok2)
    (by simp; omega) hheap ((msgp ↦ₛ msg) ∗ F) target post (by simp [wp_norm])
    (by simp [wp_norm, hrun2]) (by unfold State.spAligned at *; simpa [wp_norm] using hal2)
    (by simp [wp_norm, h8]) (by simp [wp_norm, h22]) (by simp [wp_norm, h23'])
    (by simp [wp_norm, hk2.1 24#5 (by simp), h24]) ?_)
  · simp only [wp_norm, -reduceStackFrameAt, hsp2, hsp1]
    try rw [hi_nib t _ hb]
  intro s3 ptr3 cap3 g3 off3 hok3 hpc3 hrun3 hal3 hsp3 h8' h22' h23'' hk3
  have hsp3' : s3.sp = s.sp := by rw [hsp3]; simp [wp_norm, hsp2, hsp1]
  refine sepWP_of_pre_eq ?_ (hnext s3 ptr3 cap3 g3 off3 (by simpa using hok3)
    (by rw [hpc3]; simp only [List.length_append, List.length_singleton]
        split <;> split <;> first | rfl | (exfalso; omega))
    hrun3 hal3 hsp3' h8'
    (by rw [hk3.1 22#5 (by simp)]; simp [wp_norm, hk2.1 22#5 (by simp), h20])
    (by rw [h22']; simp)
    (by rw [h23'']) (by rw [hk3.1 24#5 (by simp)]; simp [wp_norm, hk2.1 24#5 (by simp), h24]) ?_)
  · simp only [wp_norm, -reduceStackFrameAt, hsp2, hsp1, List.length_append, List.length_singleton,
      List.append_assoc, List.singleton_append]
    try rw [hi_nib t _ hb]
    try rw [lo_nib t _ hb]
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h <;> subst h <;> rw [hk3.1 _ (by simp)] <;>
        simp [wp_norm, hk2.1 _ (by simp : (19#5 : BitVec 5) ∈ [19#5, 22#5, 20#5, 24#5, 25#5, 26#5, 27#5, 28#5]),
          hk2.1 _ (by simp : (20#5 : BitVec 5) ∈ [19#5, 22#5, 20#5, 24#5, 25#5, 26#5, 27#5, 28#5]),
          hk2.1 _ (by simp : (25#5 : BitVec 5) ∈ [19#5, 22#5, 20#5, 24#5, 25#5, 26#5, 27#5, 28#5]),
          hk2.1 _ (by simp : (26#5 : BitVec 5) ∈ [19#5, 22#5, 20#5, 24#5, 25#5, 26#5, 27#5, 28#5]),
          hk2.1 _ (by simp : (27#5 : BitVec 5) ∈ [19#5, 22#5, 20#5, 24#5, 25#5, 26#5, 27#5, 28#5]),
          hk2.1 _ (by simp : (28#5 : BitVec 5) ∈ [19#5, 22#5, 20#5, 24#5, 25#5, 26#5, 27#5, 28#5]),
          hk1.1 _ (by simp : (19#5 : BitVec 5) ∈ [8#5, 19#5, 20#5, 21#5, 25#5, 26#5, 27#5, 28#5]),
          hk1.1 _ (by simp : (20#5 : BitVec 5) ∈ [8#5, 19#5, 20#5, 21#5, 25#5, 26#5, 27#5, 28#5]),
          hk1.1 _ (by simp : (25#5 : BitVec 5) ∈ [8#5, 19#5, 20#5, 21#5, 25#5, 26#5, 27#5, 28#5]),
          hk1.1 _ (by simp : (26#5 : BitVec 5) ∈ [8#5, 19#5, 20#5, 21#5, 25#5, 26#5, 27#5, 28#5]),
          hk1.1 _ (by simp : (27#5 : BitVec 5) ∈ [8#5, 19#5, 20#5, 21#5, 25#5, 26#5, 27#5, 28#5]),
          hk1.1 _ (by simp : (28#5 : BitVec 5) ∈ [8#5, 19#5, 20#5, 21#5, 25#5, 26#5, 27#5, 28#5])]
    · rw [hk3.2.1]; simp [wp_norm, hk2.2.1, hk1.2.1]
    · rw [hk3.2.2]; simp [wp_norm, hk2.2.2, hk1.2.2]

open Harness.Alloc in
set_option maxHeartbeats 16000000 in
/-- The loop from its header `0x226070`, `r` bytes still to read. -/
theorem loop (hgo : subroutine_ok Harness.Text.textProg 0x216818#64 growOneSpec)
    (msgp : BitVec 64) (msg : List (BitVec 8)) (off0 : Nat) (hl : msg.length = 32)
    (hheap : off0 + 1300 ≤ 0x1000000) (r : Nat) :
    ∀ (i t : Nat) (s : State) (ptr w0 : BitVec 64) (cap g off : Nat)
      (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    i + r = 32 → 0 < r → t < 2 ^ 32 → VecB ptr (2 * i) cap off0 g off →
    s.pc = 0x226070#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 8#5) = ptr →
    s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 i →
    s.readReg64 (.gpr 20#5) = msgp →
    s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (2 * i) →
    s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 0 →
    s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 t →
    (∀ (s' : State) (ptr' : BitVec 64) (cap' g' off' : Nat),
      VecB ptr' 64 cap' off0 g' off' →
      s'.pc = 0x2260a4#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = ptr' → K_b s s' →
      SepWP Harness.Text.textProg target s'
        (VM (s.sp + 24#64) ptr' (digs msg) cap' off0 g' off' ∗
          ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 64) ∗ stackFrameAt s.sp 112 ∗
          (msgp ↦ₛ msg) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (VM (s.sp + 24#64) ptr (digs (msg.take i)) cap off0 g off ∗ ((s.sp + 40#64) ↦₆₄ w0) ∗
        stackFrameAt s.sp 112 ∗ (msgp ↦ₛ msg) ∗ F) post := by
  induction r with
  | zero => intro i t s ptr w0 cap g off F target post hr h0; omega
  | succ r ih =>
    intro i t s ptr w0 cap g off F target post hr _ ht hok hpc hrun hal hx8 hx20 hx21 hx22 hx23 hx24
      hnext
    have hlen : (digs (msg.take i)).length = 2 * i := by
      rw [digs_length, List.length_take]; omega
    refine byte hgo s msgp ptr w0 msg (digs (msg.take i)) i t cap off0 g off hl (by omega) ht hlen
      (by rw [hlen]; exact hok) hheap F target post hpc hrun hal hx8 hx20 hx21 (by rw [hlen]; exact hx22)
      hx23 hx24 ?_
    intro s1 ptr1 cap1 g1 off1 hok1 hpc1 hrun1 hal1 hsp1 h8 h20 h22 h23 h24 hk1
    rw [← digs_take_succ msg i (by omega)]
    by_cases hlast : i + 1 = 32
    · simp only [hlast, ↓reduceIte] at hpc1
      have htk : msg.take (i + 1) = msg := by rw [hlast, ← hl, List.take_length]
      rw [htk, hlen, show 2 * i + 2 = 64 by omega]
      rw [hlen, show 2 * i + 2 = 64 by omega] at hok1
      refine sepWP_of_pre_eq ?_ (hnext s1 ptr1 cap1 g1 off1 hok1 hpc1 hrun1 hal1 hsp1 h8 hk1)
      rfl
    · simp only [hlast, ↓reduceIte] at hpc1
      rw [hlen] at hok1 h22 ⊢
      refine sepWP_of_pre_eq ?_ (ih (i + 1) _ s1 ptr1 (BitVec.ofNat 64 (2 * i + 2)) cap1 g1 off1 F target post (by omega)
        (by omega) (Nat.mod_lt _ (by decide)) (by rw [show 2 * (i + 1) = 2 * i + 2 by omega]; exact hok1)
        hpc1 hrun1 hal1 h8 h20 (by rw [hk1.1 20#5 (by simp), hx21])
        (by rw [h22]; congr 1) h23 h24 ?_)
      · rw [hsp1]
      intro s' ptr' cap' g' off' hok' hpc' hrun' hal' hsp' h8' hk'
      refine sepWP_of_pre_eq ?_ (hnext s' ptr' cap' g' off' hok' hpc' hrun' hal' (hsp'.trans hsp1) h8'
        (hk1.trans hk'))
      rw [hsp1]

end Harness.Shake.WDig32

