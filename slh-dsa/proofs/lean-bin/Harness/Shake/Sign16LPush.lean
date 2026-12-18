/-
`slh_sign_internal_with::<Shake, 16>`: a hypertree layer's signature (`sp + 0x290`'s bytes moved
to the root at `sp + 0x150`) appended to the hypertree signature `Vec<u8>` at `sp + 0x138`
(capacity, pointer, length), growing it by `do_reserve` when full (`0x22abd0` to the `memcpy`
return `0x22ac08`), and the layer step (`0x22ac08` to the loop branch).
-/
import Harness.Shake.Sign16LTail
import Harness.Shake.Sign16XPush
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Alloc

namespace Harness.Shake.Sign16

arm64_proof_prelude

/-- The bookkeeping of a `Vec<u8>` grown in steps of `g` bytes (`VIo` for `g = 16`). -/
def VIg (g off0 cap len off : Nat) (ptr : BitVec 64) : Prop :=
  len ≤ cap ∧ g ∣ len ∧ g ∣ cap ∧ cap ≤ 2 * len + g ∧ off0 + cap ≤ off ∧
  off ≤ off0 + 2 * cap ∧ off ≤ 0x1000000 ∧
  ((cap = 0 ∧ ptr = 1#64) ∨ (0 < cap ∧ ptr = newPtr1 (off - cap)))

theorem vig_empty (g off0 : Nat) (h : off0 ≤ 0x1000000) : VIg g off0 0 0 off0 1#64 :=
  ⟨by omega, Nat.dvd_zero g, Nat.dvd_zero g, by omega, by omega, by omega, h,
    Or.inl ⟨rfl, rfl⟩⟩

theorem rnc1_g (g cap : Nat) (hg : 8 < g) (h : g ∣ cap) :
    rnc1 cap g cap = if cap = 0 then g else 2 * cap := by
  unfold rnc1
  by_cases h0 : cap = 0
  · subst h0; simp only [ite_true]; split <;> split <;> omega
  · have : g ≤ cap := Nat.le_of_dvd (by omega) h
    simp only [h0, ite_false]
    split <;> split <;> omega

theorem vig_put (g off0 cap len off : Nat) (ptr : BitVec 64) (h : VIg g off0 cap len off ptr)
    (hl : len + g ≤ cap) : VIg g off0 cap (len + g) off ptr := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨hl, Nat.dvd_add h2 (Nat.dvd_refl g), h3, by omega, h5, h6, h7, h8⟩

theorem vig_full (g off0 cap len off : Nat) (ptr : BitVec 64) (h : VIg g off0 cap len off ptr)
    (hl : cap < len + g) : len = cap := by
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

theorem vig_grow (g off0 cap off : Nat) (ptr : BitVec 64) (hg : 8 < g)
    (h : VIg g off0 cap cap off ptr) (hfit : off0 + 4 * (cap + g) ≤ 0x1000000) :
    off + rnc1 cap g cap ≤ 0x1000000 ∧
    VIg g off0 (rnc1 cap g cap) cap (off + rnc1 cap g cap) (newPtr1 off) ∧
    cap + g ≤ rnc1 cap g cap := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rw [rnc1_g g cap hg h3]
  by_cases h0 : cap = 0
  · subst h0
    simp only [ite_true]
    refine ⟨by omega, ⟨by omega, h2, Nat.dvd_refl g, by omega, by omega, by omega, by omega,
      Or.inr ⟨by omega, by rw [Nat.add_sub_cancel]⟩⟩, by omega⟩
  · have hgc : g ≤ cap := Nat.le_of_dvd (by omega) h3
    simp only [h0, ite_false]
    refine ⟨by omega, ⟨by omega, h2, Nat.dvd_mul_left_of_dvd h3 2, by omega, by omega, by omega,
      by omega, Or.inr ⟨by omega, by rw [Nat.add_sub_cancel]⟩⟩, by omega⟩

/-- Room for `g` bytes. -/
theorem vmo_room_g (vp ptr : BitVec 64) (off0 cap off g : Nat) (data : List (BitVec 8))
    (hl : data.length + g ≤ cap) (hc : cap < 2 ^ 62) :
    VMo vp off0 cap ptr off data =
      ((vp ↦₆₄ BitVec.ofNat 64 cap) ∗ ((vp + 8#64) ↦₆₄ ptr) ∗ (ptr ↦ₛ data) ∗
       memRegion (ptr + BitVec.ofNat 64 data.length) g ∗
       memRegion (ptr + BitVec.ofNat 64 (data.length + g)) (cap - (data.length + g)) ∗
       memRegion (newPtr1 off0) (off - off0 - cap) ∗ HeapAt off) := by
  unfold VMo
  rw [memRegion_split' (b := ptr + BitVec.ofNat 64 data.length) (n := g)
    (k := cap - (data.length + g)) (b' := ptr + BitVec.ofNat 64 (data.length + g))
    (by omega) (by rw [BitVec.ofNat_add, BitVec.add_assoc]) (by omega)]
  simp only [sepConj_assoc]

/-- `g` bytes written into the room. -/
theorem vmo_put_g (vp ptr : BitVec 64) (off0 cap off g : Nat) (data bs : List (BitVec 8))
    (hbs : bs.length = g) (R : SepProp) :
    ((vp ↦₆₄ BitVec.ofNat 64 cap) ∗ ((vp + 8#64) ↦₆₄ ptr) ∗ (ptr ↦ₛ data) ∗
       ((ptr + BitVec.ofNat 64 data.length) ↦ₛ bs) ∗
       memRegion (ptr + BitVec.ofNat 64 (data.length + g)) (cap - (data.length + g)) ∗
       memRegion (newPtr1 off0) (off - off0 - cap) ∗ HeapAt off ∗ R) =
      (VMo vp off0 cap ptr off (data ++ bs) ∗ R) := by
  unfold VMo
  rw [pointsToBytes_append, List.length_append, hbs]
  simp only [sepConj_assoc]

/-- The arena after growth by `g`: the old buffer joins the used arena. -/
theorem vmo_grow_g (vp ptr : BitVec 64) (off0 cap off g : Nat) (data : List (BitVec 8))
    (hd : data.length = cap) (hv : VIg g off0 cap cap off ptr) (R : SepProp) :
    ((vp ↦₆₄ BitVec.ofNat 64 (rnc1 cap g cap)) ∗ ((vp + 8#64) ↦₆₄ newPtr1 off) ∗
       (newPtr1 off ↦ₛ data) ∗
       memRegion (newPtr1 off + BitVec.ofNat 64 cap) (rnc1 cap g cap - cap) ∗
       (ptr ↦ₛ data) ∗ memRegion (0x244638#64 + BitVec.ofNat 64 off) (off - off) ∗
       HeapAt (off + rnc1 cap g cap) ∗ memRegion (newPtr1 off0) (off - off0 - cap) ∗ R) ⊢
      (VMo vp off0 (rnc1 cap g cap) (newPtr1 off) (off + rnc1 cap g cap) data ∗ R) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv
  have hr : off + rnc1 cap g cap - off0 - rnc1 cap g cap = off - off0 := by omega
  unfold VMo
  rw [hr, hd, Nat.sub_self, memRegion_zero, emp_sepConj]
  have hold : (ptr ↦ₛ data) ∗ memRegion (newPtr1 off0) (off - off0 - cap) ⊢
      memRegion (newPtr1 off0) (off - off0) := by
    rcases h8 with ⟨hc0, hp⟩ | ⟨hc0, hp⟩
    · subst hc0
      rw [List.length_eq_zero_iff.mp hd, pointsToBytes_nil, emp_sepConj, Nat.sub_zero]
      exact Entails.refl _
    · refine Entails.trans (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length hd)) ?_
      rw [sepConj_comm, ← memRegion_split' (b := newPtr1 off0) (b' := ptr) (n := off - off0 - cap)
        (k := cap) (N := off - off0) (by omega) ?_ (by omega)]
      · exact Entails.refl _
      · rw [hp, newPtr1, newPtr1, ← Fpk16.heap_add]; congr 2; omega
  refine Entails.trans (Entails.of_eq (?_ : _ = (((ptr ↦ₛ data) ∗ memRegion (newPtr1 off0)
    (off - off0 - cap)) ∗ (vp ↦₆₄ BitVec.ofNat 64 (rnc1 cap g cap)) ∗
    ((vp + 8#64) ↦₆₄ newPtr1 off) ∗ (newPtr1 off ↦ₛ data) ∗
    memRegion (newPtr1 off + BitVec.ofNat 64 cap) (rnc1 cap g cap - cap) ∗
    HeapAt (off + rnc1 cap g cap) ∗ R))) (Entails.trans (sepConj_mono_left hold)
      (Entails.of_eq ?_))
  · ac_rfl
  · ac_rfl

theorem ult_nat (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ult (BitVec.ofNat 64 y) = decide (x < y) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-- What the hypertree push keeps. -/
abbrev KLP : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 24#5, 25#5, 27#5, 28#5, 29#5]

set_option maxHeartbeats 80000000 in
theorem lpush (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (s : State)
    (ptr : BitVec 64) (off0 cap off g : Nat) (data sig : List (BitVec 8)) (hsg : sig.length = g)
    (hg8 : 8 < g) (hv : VIg g off0 cap data.length off ptr)
    (hfit : off0 + 4 * (data.length + g) ≤ 0x1000000) (sigp r0 r1 q0 q1 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22abd0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 g)
    (hx27 : s.readReg64 (.gpr 27#5) = sigp)
    (hnext : ∀ (s' : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat),
      VIg g off0 cap' (data.length + g) off' ptr' →
      s'.pc = 0x22ac08#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 data.length →
      s'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 g → KeepRegs KLP s s' →
      SepWP Harness.Text.textProg target s'
        (VMo (s.sp + 312#64) off0 cap' ptr' off' (data ++ sig) ∗
         ((s.sp + 328#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ (sigp ↦ₛ sig) ∗
         ((s.sp + 336#64) ↦₆₄ r0) ∗ ((s.sp + 344#64) ↦₆₄ r1) ∗
         ((s.sp + 656#64) ↦₆₄ r0) ∗ ((s.sp + 664#64) ↦₆₄ r1) ∗
         stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VMo (s.sp + 312#64) off0 cap ptr off data ∗
       ((s.sp + 328#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ (sigp ↦ₛ sig) ∗
       ((s.sp + 336#64) ↦₆₄ q0) ∗ ((s.sp + 344#64) ↦₆₄ q1) ∗
       ((s.sp + 656#64) ↦₆₄ r0) ∗ ((s.sp + 664#64) ↦₆₄ r1) ∗
       stackFrameAt s.sp 112 ∗ F) post := by
  have hcode := sign16_hasCode
  have hv' := hv
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv'
  have hsub := sub_ofNat' cap data.length h1 (by omega)
  have hz : (BitVec.ofNat 64 g == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
    simp; omega
  by_cases hroom : data.length + g ≤ cap
  · rw [vmo_room_g _ _ _ _ _ _ _ hroom (by omega)]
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
       memRegion (newPtr1 off0) (off - off0 - cap) ∗ HeapAt off ∗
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
    refine sepWP_of_pre_eq ?_ (hnext sf cap ptr off (vig_put _ _ _ _ _ _ hv hroom) hpcf hrunf half
      hspf (by simp [c23]) (by simp [c26, hx26]) ?_)
    · rw [← vmo_put_g _ _ _ _ _ _ _ _ hsg]
      simp only [wp_norm, HeapAt, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
    · refine ⟨fun r hr => ?_, ?_, ?_⟩
      · simp only [KLP, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;>
          simp [wp_norm, c19, c20, c21, c22, c24, c25, c27, c28, cfp]
      · simp [wp_norm, cfp]
      · simp [wp_norm, cv]
  · have hfull := vig_full _ _ _ _ _ _ hv (by omega)
    obtain ⟨hfit', hv2, hroom2⟩ := vig_grow g off0 cap off ptr hg8 (hfull ▸ hv) (by omega)
    unfold VMo
    rw [hfull, Nat.sub_self, memRegion_zero, emp_sepConj]
    simp only [sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
    wp_sym_steps 8
    have hult0 : (0#64).ult (BitVec.ofNat 64 g) = true := by
      rw [show (0#64) = BitVec.ofNat 64 0 from rfl, ult_nat _ _ (by omega) (by omega)]
      simp; omega
    simp only [BitVec.sub_self, hult0, ite_true]
    wp_sym_steps 6
    refine sepWP_of_pre_eq ?_ (call_dr1 hdr _ (s.sp + 312#64) ptr cap cap g off data hfull
      (by omega) (by omega) (by omega) hfit'
      (memRegion (newPtr1 off0) (off - off0 - cap) ∗ ((s.sp + 328#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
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
    refine SepWP.weaken_pre ?_ (call_memcpy hmc _ (newPtr1 off + BitVec.ofNat 64 cap)
      sigp sig (by omega)
      (((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 (rnc1 cap g cap)) ∗
       ((s.sp + 320#64) ↦₆₄ newPtr1 off) ∗ (newPtr1 off ↦ₛ data) ∗
       memRegion (newPtr1 off + BitVec.ofNat 64 (cap + g)) (rnc1 cap g cap - (cap + g)) ∗
       memRegion (newPtr1 off0) (off + rnc1 cap g cap - off0 - rnc1 cap g cap) ∗
       HeapAt (off + rnc1 cap g cap) ∗
       ((s.sp + 328#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 336#64) ↦₆₄ r0) ∗ ((s.sp + 344#64) ↦₆₄ r1) ∗
       ((s.sp + 656#64) ↦₆₄ r0) ∗ ((s.sp + 664#64) ↦₆₄ r1) ∗ stackFrameAt s.sp 112 ∗ F)
      0x22ac08#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · have E := vmo_grow_g (s.sp + 312#64) ptr off0 cap off g data hfull (hfull ▸ hv)
        (((s.sp + 328#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ (sigp ↦ₛ sig) ∗
         ((s.sp + 336#64) ↦₆₄ r0) ∗ ((s.sp + 344#64) ↦₆₄ r1) ∗
         ((s.sp + 656#64) ↦₆₄ r0) ∗ ((s.sp + 664#64) ↦₆₄ r1) ∗
         stackFrameAt s.sp 112 ∗ F)
      rw [vmo_room_g _ _ _ _ _ _ _ (by rw [hfull]; exact hroom2) hc62, hfull] at E
      refine Entails.trans (Entails.of_eq ?_) (Entails.trans E (Entails.of_eq ?_))
      · simp only [wp_norm, hspf, newPtr1, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
      · simp only [wp_norm, hspf, hsg]; ac_rfl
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
    have hv3 := vig_put _ _ _ _ _ _ hv2 hroom2
    rw [← hfull] at hv3
    refine sepWP_of_pre_eq ?_ (hnext sf2 _ _ _ hv3 hpc2 hrun2 hal2 (by rw [hsp2, hspf])
      (by simp [d23, hfull]) (by simp [d26, c26, hx26]) ?_)
    · rw [← vmo_put_g _ _ _ _ _ _ _ _ hsg]
      simp only [wp_norm, HeapAt, hfull, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
    · refine ⟨fun r hr => ?_, ?_, ?_⟩
      · simp only [KLP, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;>
          simp [wp_norm, c19, c20, c21, c22, c24, c25, c27, c28, cfp, d19, d20, d21, d22, d24,
            d25, d27, d28, dfp]
      · simp [wp_norm, cfp, dfp]
      · simp [wp_norm, cv, dv]

/-- What the layer step keeps. -/
abbrev KLS : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 24#5, 28#5, 29#5]

set_option maxHeartbeats 16000000 in
/-- `0x22ac08`: the hypertree signature length stored, the next leaf `tree & mask` in `x25`
(below `2^32`), the next tree `tree >> hp` at `sp + 0x98`, the layer `L + 1` in `w23`, and the
branch to the next layer or out of the loop. -/
theorem lstep (s : State) (len g L d hp : Nat) (tree mask : BitVec 64) (z : BitVec 64)
    (hlg : len + g < 2 ^ 64) (hL : L + 1 < 2 ^ 32) (hd : d < 2 ^ 32) (hp64 : hp < 64)
    (hlf : (tree &&& mask).toNat < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ac08#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 len)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 g)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (L + 1))
    (hnext : ∀ s' : State, s'.pc = (if L + 1 = d then 0x22aeb4#64 else 0x22a794#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (L + 1) →
      s'.readReg64 (.gpr 25#5) = (tree &&& mask) →
      s'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (len + g) →
      s'.readReg64 (.gpr 27#5) = 1#64 → KeepRegsV KLS s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ ((s.sp + 32#64) ↦₆₄ mask) ∗
         ((s.sp + 48#64) ↦₃₂ BitVec.ofNat 32 d) ∗ ((s.sp + 152#64) ↦₆₄ (tree >>> hp)) ∗
         ((s.sp + 328#64) ↦₆₄ BitVec.ofNat 64 (len + g)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ ((s.sp + 32#64) ↦₆₄ mask) ∗
       ((s.sp + 48#64) ↦₃₂ BitVec.ofNat 32 d) ∗ ((s.sp + 152#64) ↦₆₄ tree) ∗
       ((s.sp + 328#64) ↦₆₄ z) ∗ F) post := by
  have hcode := sign16_hasCode
  have hsh : ((tree &&& mask) >>> 32 == 0#64) = true := by
    rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlf]; rfl
  have esh : tree >>> ((BitVec.ofNat 64 hp).toNat % 64) = tree >>> hp := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : hp < 2 ^ 64), Nat.mod_eq_of_lt hp64]
  have e32 : BitVec.setWidth 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 d)) = BitVec.ofNat 32 d := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_ofNat]
    omega
  have e33 : BitVec.setWidth 32 (BitVec.ofNat 64 (L + 1)) = BitVec.ofNat 32 (L + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have ea : BitVec.ofNat 64 len + BitVec.ofNat 64 g = BitVec.ofNat 64 (len + g) := by
    rw [BitVec.ofNat_add]
  wp_sym_steps 7
  simp only [hsh, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, ea]
  wp_sym_steps 7
  simp only [esh, e32, e33]
  wp_sym_steps 1
  have hiff : (BitVec.ofNat 32 (L + 1) = BitVec.ofNat 32 d) ↔ L + 1 = d := by
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    · intro h; rw [h]
  have e64 : BitVec.zeroExtend 64 (BitVec.ofNat 32 (L + 1)) = BitVec.ofNat 64 (L + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_ofNat]
    omega
  simp only [bne_iff_ne, ne_eq, hiff]
  by_cases hc : L + 1 = d
  · simp only [hc, not_true_eq_false, ite_false]
    wp_sym_steps 1
    refine hnext _ (by simp [wp_norm, hc]) (by simp [wp_norm, hrun])
      (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
      (by simp [wp_norm, e64, ← hc]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
      ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KLS, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
  · simp only [hc, not_false_eq_true, ite_true]
    refine hnext _ (by simp [wp_norm, hc]) (by simp [wp_norm, hrun])
      (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
      (by simp [wp_norm, e64]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
      ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KLS, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Sign16
