/-
\`slh_sign_internal_with::<Shake, 16>\` hypertree layers: the hypertree signature \`Vec<u8>\` at
\`sp + 0x138\` stays alive across layers while every layer allocates above it (digits, WOTS and
authentication buffers, the \`xmss_pk\` scratch), so the buffer is not the last arena block. \`VJ\`
describes the buffer without the arena (\`HeapAt\` and the abandoned blocks are kept apart, the
latter as an arbitrary leftover \`J\`), and \`lpushJ\` is \`lpush\` for it.
-/
import Harness.Shake.Sign16LPush
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Alloc

namespace Harness.Shake.Sign16

arm64_proof_prelude

/-- A \`Vec<u8>\` at \`vp\`: capacity and pointer cells, the live bytes and the spare capacity. -/
def VJ (vp : BitVec 64) (cap : Nat) (ptr : BitVec 64) (data : List (BitVec 8)) : SepProp :=
  (vp ↦₆₄ BitVec.ofNat 64 cap) ∗ ((vp + 8#64) ↦₆₄ ptr) ∗ (ptr ↦ₛ data) ∗
  memRegion (ptr + BitVec.ofNat 64 data.length) (cap - data.length)

/-- Its bookkeeping when grown in steps of \`g\` bytes. -/
def VJg (g cap len : Nat) : Prop :=
  len ≤ cap ∧ g ∣ len ∧ g ∣ cap ∧ cap ≤ 2 * len + g

theorem vj_empty (vp : BitVec 64) (g : Nat) :
    VJg g 0 0 ∧ VJ vp 0 1#64 [] = ((vp ↦₆₄ 0#64) ∗ ((vp + 8#64) ↦₆₄ 1#64)) := by
  refine ⟨⟨by omega, Nat.dvd_zero g, Nat.dvd_zero g, by omega⟩, ?_⟩
  simp only [VJ, pointsToBytes_nil, List.length_nil, Nat.sub_self, memRegion_zero, emp_sepConj,
    sepConj_emp]

theorem vjg_full (g cap len : Nat) (h : VJg g cap len) (hl : cap < len + g) : len = cap := by
  obtain ⟨h1, ⟨b, hb⟩, ⟨a, ha⟩, -⟩ := h
  subst hb ha
  have : a < b + 1 := by
    have h' : g * a < g * (b + 1) := by rw [Nat.mul_add, Nat.mul_one]; exact hl
    exact Nat.lt_of_mul_lt_mul_left h'
  have : b ≤ a := by
    rcases Nat.eq_zero_or_pos g with hg | hg
    · subst hg; simp at hl
    · exact Nat.le_of_mul_le_mul_left h1 hg
  have : a = b := by omega
  rw [this]

theorem vjg_put (g cap len : Nat) (h : VJg g cap len) (hl : len + g ≤ cap) :
    VJg g cap (len + g) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨hl, Nat.dvd_add h2 (Nat.dvd_refl g), h3, by omega⟩

theorem vjg_grow (g cap : Nat) (hg : 8 < g) (h : VJg g cap cap) :
    VJg g (rnc1 cap g cap) (cap + g) ∧ cap + g ≤ rnc1 cap g cap ∧
    rnc1 cap g cap ≤ 2 * (cap + g) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [rnc1_g g cap hg h3]
  by_cases h0 : cap = 0
  · subst h0
    simp only [ite_true]
    exact ⟨⟨by omega, by simpa using Nat.dvd_refl g, Nat.dvd_refl g, by omega⟩, by omega, by omega⟩
  · have hgc : g ≤ cap := Nat.le_of_dvd (by omega) h3
    simp only [h0, ite_false]
    exact ⟨⟨by omega, Nat.dvd_add h2 (Nat.dvd_refl g), Nat.dvd_mul_left_of_dvd h3 2, by omega⟩,
      by omega, by omega⟩

/-- Room for \`g\` bytes. -/
theorem vj_room (vp ptr : BitVec 64) (cap g : Nat) (data : List (BitVec 8))
    (hl : data.length + g ≤ cap) (hc : cap < 2 ^ 62) :
    VJ vp cap ptr data =
      ((vp ↦₆₄ BitVec.ofNat 64 cap) ∗ ((vp + 8#64) ↦₆₄ ptr) ∗ (ptr ↦ₛ data) ∗
       memRegion (ptr + BitVec.ofNat 64 data.length) g ∗
       memRegion (ptr + BitVec.ofNat 64 (data.length + g)) (cap - (data.length + g))) := by
  unfold VJ
  rw [memRegion_split' (b := ptr + BitVec.ofNat 64 data.length) (n := g)
    (k := cap - (data.length + g)) (b' := ptr + BitVec.ofNat 64 (data.length + g))
    (by omega) (by rw [BitVec.ofNat_add, BitVec.add_assoc]) (by omega)]

/-- \`g\` bytes written into the room. -/
theorem vj_put (vp ptr : BitVec 64) (cap g : Nat) (data bs : List (BitVec 8))
    (hbs : bs.length = g) (R : SepProp) :
    ((vp ↦₆₄ BitVec.ofNat 64 cap) ∗ ((vp + 8#64) ↦₆₄ ptr) ∗ (ptr ↦ₛ data) ∗
       ((ptr + BitVec.ofNat 64 data.length) ↦ₛ bs) ∗
       memRegion (ptr + BitVec.ofNat 64 (data.length + g)) (cap - (data.length + g)) ∗ R) =
      (VJ vp cap ptr (data ++ bs) ∗ R) := by
  unfold VJ
  rw [pointsToBytes_append, List.length_append, hbs]
  simp only [sepConj_assoc]

/-- \`VMo\` is \`VJ\` with the arena below it and the heap. -/
theorem vmo_vj (vp ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8)) :
    VMo vp off0 cap ptr off data =
      (VJ vp cap ptr data ∗ memRegion (newPtr1 off0) (off - off0 - cap) ∗ HeapAt off) := by
  unfold VMo VJ
  simp only [sepConj_assoc]

set_option maxHeartbeats 80000000 in
/-- \`lpush\` for a hypertree signature buffer anywhere in the arena: the layer signature appended,
by \`do_reserve\` at the heap top when full (the old buffer is left behind in \`J\`). -/
theorem lpushJ (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (s : State)
    (ptr : BitVec 64) (cap off g : Nat) (data sig : List (BitVec 8)) (hsg : sig.length = g)
    (hg8 : 8 < g) (hv : VJg g cap data.length)
    (hfit : off + 2 * (data.length + g) ≤ 0x1000000) (sigp r0 r1 q0 q1 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22abd0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 g)
    (hx27 : s.readReg64 (.gpr 27#5) = sigp)
    (hnext : ∀ (s' : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat) (J : SepProp),
      VJg g cap' (data.length + g) → off ≤ off' → off' ≤ off + 2 * (data.length + g) →
      s'.pc = 0x22ac08#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 data.length →
      s'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 g → KeepRegs KLP s s' →
      SepWP Harness.Text.textProg target s'
        (VJ (s.sp + 312#64) cap' ptr' (data ++ sig) ∗ HeapAt off' ∗ J ∗
         ((s.sp + 328#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ (sigp ↦ₛ sig) ∗
         ((s.sp + 336#64) ↦₆₄ r0) ∗ ((s.sp + 344#64) ↦₆₄ r1) ∗
         ((s.sp + 656#64) ↦₆₄ r0) ∗ ((s.sp + 664#64) ↦₆₄ r1) ∗
         stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VJ (s.sp + 312#64) cap ptr data ∗ HeapAt off ∗
       ((s.sp + 328#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ (sigp ↦ₛ sig) ∗
       ((s.sp + 336#64) ↦₆₄ q0) ∗ ((s.sp + 344#64) ↦₆₄ q1) ∗
       ((s.sp + 656#64) ↦₆₄ r0) ∗ ((s.sp + 664#64) ↦₆₄ r1) ∗
       stackFrameAt s.sp 112 ∗ F) post := by
  have hcode := sign16_hasCode
  have hv' := hv
  obtain ⟨h1, h2, h3, h4⟩ := hv'
  have hsub := sub_ofNat' cap data.length h1 (by omega)
  have hz : (BitVec.ofNat 64 g == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
    simp; omega
  by_cases hroom : data.length + g ≤ cap
  · rw [vj_room _ _ _ _ _ hroom (by omega)]
    simp only [sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
    wp_sym_steps 8
    rw [ult_nat _ _ (by omega) (by omega)]
    simp only [show ¬ cap - data.length < g by omega, decide_false, Bool.false_eq_true, ite_false]
    wp_sym_steps 1
    try simp only [hz, Bool.false_eq_true, ite_false]
    wp_sym_steps 5
    refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (ptr + BitVec.ofNat 64 data.length)
      sigp sig (by omega)
      (((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((s.sp + 320#64) ↦₆₄ ptr) ∗ (ptr ↦ₛ data) ∗
       memRegion (ptr + BitVec.ofNat 64 (data.length + g)) (cap - (data.length + g)) ∗
       HeapAt off ∗
       ((s.sp + 328#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       ((s.sp + 336#64) ↦₆₄ r0) ∗ ((s.sp + 344#64) ↦₆₄ r1) ∗
       ((s.sp + 656#64) ↦₆₄ r0) ∗ ((s.sp + 664#64) ↦₆₄ r1) ∗ stackFrameAt s.sp 112 ∗ F)
      0x22ac08#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [hsg, wp_norm, HeapAt]; ac_rfl
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm, hx27]
    · simp [wp_norm, hsg, hx26]
    intro sf hpcf hrunf half hspf hcs _
    obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
    simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
    refine sepWP_of_pre_eq ?_ (hnext sf cap ptr off emp (vjg_put _ _ _ hv hroom) (Nat.le_refl _)
      (by omega) hpcf hrunf half hspf (by simp [c23]) (by simp [c26, hx26]) ?_)
    · rw [emp_sepConj, ← sepConj_assoc, ← vj_put _ _ _ _ _ _ hsg]
      simp only [wp_norm, HeapAt, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]; ac_rfl
    · refine ⟨fun r hr => ?_, ?_, ?_⟩
      · simp only [KLP, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;>
          simp [wp_norm, c19, c20, c21, c22, c24, c25, c27, c28, cfp]
      · simp [wp_norm, cfp]
      · simp [wp_norm, cv]
  · have hfull := vjg_full _ _ _ hv (by omega)
    obtain ⟨hv2, hroom2, hbig⟩ := vjg_grow g cap hg8 (hfull ▸ hv)
    have hfit' : off + rnc1 cap g cap ≤ 0x1000000 := by omega
    unfold VJ
    rw [hfull, Nat.sub_self, memRegion_zero, sepConj_emp]
    simp only [sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
    wp_sym_steps 8
    have hult0 : (0#64).ult (BitVec.ofNat 64 g) = true := by
      rw [show (0#64) = BitVec.ofNat 64 0 from rfl, ult_nat _ _ (by omega) (by omega)]
      simp; omega
    simp only [BitVec.sub_self, hult0, ite_true]
    wp_sym_steps 6
    refine sepWP_of_pre_eq ?_ (call_dr1 hdr _ (s.sp + 312#64) ptr cap cap g off data hfull
      (by omega) (by omega) (by omega) hfit'
      (((s.sp + 328#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       (sigp ↦ₛ sig) ∗ ((s.sp + 336#64) ↦₆₄ r0) ∗ ((s.sp + 344#64) ↦₆₄ r1) ∗
       ((s.sp + 656#64) ↦₆₄ r0) ∗ ((s.sp + 664#64) ↦₆₄ r1) ∗ F)
      0x22ac60#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [wp_norm, HeapAt, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm, hfull]
    · simp [wp_norm, hx26]
    · simp [wp_norm]
    · simp [wp_norm]
    intro sf hpcf hrunf half hspf hcs
    obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
    simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
    rw [← hspf]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    wp_sym_steps 7
    have hc62 : rnc1 cap g cap < 2 ^ 62 := by omega
    have hsplit := memRegion_split' (b := newPtr1 off + BitVec.ofNat 64 cap) (n := g)
      (k := rnc1 cap g cap - (cap + g)) (b' := newPtr1 off + BitVec.ofNat 64 (cap + g))
      (N := rnc1 cap g cap - cap) (by omega)
      (by simp only [newPtr1, BitVec.ofNat_add, BitVec.add_assoc]) (by omega)
    simp only [wp_norm, newPtr1, BitVec.add_assoc, BitVec.reduceAdd] at hsplit
    refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (newPtr1 off + BitVec.ofNat 64 cap)
      sigp sig (by omega)
      (((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 (rnc1 cap g cap)) ∗
       ((s.sp + 320#64) ↦₆₄ newPtr1 off) ∗ (newPtr1 off ↦ₛ data) ∗
       memRegion (newPtr1 off + BitVec.ofNat 64 (cap + g)) (rnc1 cap g cap - (cap + g)) ∗
       HeapAt (off + rnc1 cap g cap) ∗
       ((ptr ↦ₛ data) ∗ memRegion (0x244638#64 + BitVec.ofNat 64 off) (off - off)) ∗
       ((s.sp + 328#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 336#64) ↦₆₄ r0) ∗ ((s.sp + 344#64) ↦₆₄ r1) ∗
       ((s.sp + 656#64) ↦₆₄ r0) ∗ ((s.sp + 664#64) ↦₆₄ r1) ∗ stackFrameAt s.sp 112 ∗ F)
      0x22ac08#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [wp_norm, hspf, hsg, HeapAt, newPtr1, BitVec.add_assoc, BitVec.reduceAdd, hsplit]
      ac_rfl
    · simp [wp_norm]
    · simp [wp_norm, hrunf]
    · unfold State.spAligned at *; simpa [wp_norm] using half
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm, hx27, c27]
    · simp [wp_norm, hsg, hx26, c26]
    intro sf2 hpc2 hrun2 hal2 hsp2 hcs2 _
    obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs2
    simp only [wp_norm] at hsp2 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv
    have hv2' : VJg g (rnc1 cap g cap) (data.length + g) := by rw [hfull]; exact hv2
    refine sepWP_of_pre_eq ?_ (hnext sf2 (rnc1 cap g cap) (newPtr1 off) (off + rnc1 cap g cap)
      ((ptr ↦ₛ data) ∗ memRegion (0x244638#64 + BitVec.ofNat 64 off) (off - off)) hv2' (by omega) (by omega) hpc2 hrun2 hal2
      (by rw [hsp2, hspf]) (by simp [d23, hfull]) (by simp [d26, c26, hx26]) ?_)
    · rw [← sepConj_assoc, ← vj_put _ _ _ _ _ _ hsg]
      simp only [wp_norm, HeapAt, hfull, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
      ac_rfl
    · refine ⟨fun r hr => ?_, ?_, ?_⟩
      · simp only [KLP, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;>
          simp [wp_norm, c19, c20, c21, c22, c24, c25, c27, c28, cfp, d19, d20, d21, d22, d24,
            d25, d27, d28, dfp]
      · simp [wp_norm, cfp, dfp]
      · simp [wp_norm, cv, dv]

end Harness.Shake.Sign16
