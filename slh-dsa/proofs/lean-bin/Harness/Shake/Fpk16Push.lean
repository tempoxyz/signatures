/-
`fors_pk_from_sig::<16>`'s `base_2b`: pushing one digit into the `Vec<u32>`, growing it through
`RawVec::grow_one` when full.
-/
import Harness.Shake.Fpk16Base
import Harness.Alloc.GrowOne
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps

namespace Harness.Shake.Fpk16

arm64_proof_prelude

/-- The bytes of a `Vec<u32>` holding the digits `ds`. -/
def enc (ds : List Nat) : List (BitVec 8) := ds.flatMap fun d => unpack32 (BitVec.ofNat 32 d)

@[simp] theorem enc_length (ds : List Nat) : (enc ds).length = 4 * ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [enc, List.flatMap_cons, List.length_append, unpack32_length, List.length_cons]
    rw [enc] at ih; omega

theorem enc_snoc (ds : List Nat) (d : Nat) :
    enc (ds ++ [d]) = enc ds ++ unpack32 (BitVec.ofNat 32 d) := by
  simp [enc, List.flatMap_append]

theorem mem4_cell (p : BitVec 64) (F : SepProp) :
    memRegion p 4 ∗ F ⊢ ∃∗ w : BitVec 32, (p ↦₃₂ w) ∗ F := by
  rw [memRegion_eq_exists_bytes p 4 (by decide), sepExists_sepConj_left]
  refine Entails.sepExists_elim fun bs => ?_
  rw [sepConj_assoc]
  refine Entails.pure_left fun hl => ?_
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, bs⟩⟩⟩⟩⟩ <;> simp at hl
  rw [pointsToBytes4_eq_pointsTo32]
  exact Entails.sepExists_intro (P := fun w : BitVec 32 => (p ↦₃₂ w) ∗ F) _

theorem addr4 (ptr : BitVec 64) (len : Nat) :
    ptr + BitVec.ofNat 64 (4 * (len + 1)) = ptr + BitVec.ofNat 64 (4 * len) + BitVec.ofNat 64 4 := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

set_option maxHeartbeats 16000000 in
/-- `0x22b8e8` with room in the buffer: the digit appended to the encoded `Vec`. -/
theorem push_room (s : State) (ptr w0 : BitVec 64) (ds : List Nat) (cap a bits T k : Nat)
    (ha : a < 24) (hab : a ≤ bits) (hb8 : bits < a + 8) (hlt : ds.length < cap)
    (hcap : cap < 2 ^ 28) (hk : k < 2 ^ 28)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b8e8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = ptr)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 ds.length)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 bits)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (T % 2 ^ 32))
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (2 ^ a - 1))
    (hnext : ∀ s' : State, s'.pc = (if ds.length + 1 = k then 0x22b950#64 else 0x22b90c#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (ds.length + 1) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (bits - a) →
      K_s s s' →
      SepWP Harness.Text.textProg target s'
        ((ptr ↦ₛ enc (ds ++ [(T >>> (bits - a)) % 2 ^ a])) ∗
          memRegion (ptr + BitVec.ofNat 64 (4 * (ds.length + 1))) (4 * cap - 4 * (ds.length + 1)) ∗
          ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 k) ∗
          ((s.sp + 688#64) ↦₆₄ BitVec.ofNat 64 (ds.length + 1)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((ptr ↦ₛ enc ds) ∗ memRegion (ptr + BitVec.ofNat 64 (4 * ds.length)) (4 * cap - 4 * ds.length) ∗
        ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 k) ∗ ((s.sp + 688#64) ↦₆₄ w0) ∗ F) post := by
  rw [memRegion_split' (n := 4) (k := 4 * cap - 4 * (ds.length + 1))
    (b' := ptr + BitVec.ofNat 64 (4 * (ds.length + 1))) (by omega) (addr4 ptr _) (by omega)]
  refine SepWP.weaken_pre (Entails.trans (Entails.of_eq (by
      rw [show ∀ A B C D E G : SepProp, A ∗ (B ∗ C) ∗ D ∗ E ∗ G = B ∗ (D ∗ E ∗ A ∗ C ∗ G) from by
        intro A B C D E G; ac_rfl]))
    (mem4_cell _ _)) ?_
  refine SepWP.exists_elim fun w1 => ?_
  refine store s ptr w0 w1 a bits ds.length T k ha hab hb8 (by omega) hk _ target post hpc hrun hal
    hx8 hx20 hx22 hx23 hx27 hx28 ?_
  intro s' hpc' hrun' hal' hsp' h20 h22 hk'
  refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' hsp' h20 h22 hk')
  rw [enc_snoc, pointsToBytes_append, enc_length, ← pointsTo32_eq_pointsToBytes]
  ac_rfl

open Harness.Alloc in
/-- The `Vec<u32>` at `sp + 0x2a0`, its buffer and the bump arena from `off0`: the garbage of
earlier buffers (`g` bytes), then the live buffer, then the free tail. -/
abbrev VecMem (sp ptr : BitVec 64) (ds : List Nat) (cap off0 g off : Nat) : SepProp :=
  ((sp + 672#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((sp + 680#64) ↦₆₄ ptr) ∗
  (ptr ↦ₛ enc ds) ∗ memRegion (ptr + BitVec.ofNat 64 (4 * ds.length)) (4 * cap - 4 * ds.length) ∗
  memRegion (0x244638#64 + BitVec.ofNat 64 off0) g ∗ HeapAt off

/-- The facts that go with `VecMem`: the buffer is dangling (`4`) while the capacity is 0, else it
sits right after the garbage and ends at the arena offset. -/
def VecOk (ptr : BitVec 64) (len cap off0 g off : Nat) : Prop :=
  len ≤ cap ∧ cap ≤ 2 * len + 4 ∧ off ≤ off0 + 12 * cap ∧ off ≤ 0x1000000 ∧
  ((cap = 0 ∧ ptr = 4#64 ∧ off = off0 ∧ g = 0) ∨
   (0 < cap ∧ ptr = 0x244638#64 + BitVec.ofNat 64 (off0 + g) ∧ off = off0 + g + 4 * cap))

theorem heap_add (x y : Nat) :
    0x244638#64 + BitVec.ofNat 64 (x + y) = 0x244638#64 + BitVec.ofNat 64 x + BitVec.ofNat 64 y := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

open Harness.Alloc in
/-- After a grow, the old buffer and the alignment gap join the garbage. -/
theorem garbage_merge (ptr : BitVec 64) (ds : List Nat) (cap off0 g off : Nat)
    (hok : VecOk ptr ds.length cap off0 g off) (hlen : ds.length = cap) :
    memRegion (0x244638#64 + BitVec.ofNat 64 off0) g ∗ (ptr ↦ₛ enc ds) ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 off) (r4 off - off) ⊢
    memRegion (0x244638#64 + BitVec.ofNat 64 off0) (r4 off - off0) := by
  obtain ⟨_, _, _, hoff, ⟨hc, hp, ho, hg⟩ | ⟨hc, hp, ho⟩⟩ := hok
  · subst hp ho hg
    have : ds = [] := List.eq_nil_of_length_eq_zero (hlen.trans hc)
    subst this
    simp only [enc, List.flatMap_nil, pointsToBytes_nil, memRegion_zero, emp_sepConj]
    exact Entails.refl _
  · refine Entails.trans (sepConj_mono_right (sepConj_mono_left
      (pointsToBytes_entails_memRegion_of_length (a := ptr) (n := 4 * cap) (by simp [hlen])))) ?_
    rw [← sepConj_assoc, ← memRegion_split' (N := g + 4 * cap) rfl (by rw [hp, heap_add]) (by omega),
      ← memRegion_split' (N := r4 off - off0) (n := g + 4 * cap) (k := r4 off - off)
        (by unfold r4; omega) (by rw [ho, show off0 + g + 4 * cap = off0 + (g + 4 * cap) by omega, heap_add])
        (by unfold r4; omega)]
    exact Entails.refl _

/-- What `emit` leaves alone. -/
abbrev K_e (s0 s : State) : Prop :=
  KeepRegs [19#5, 21#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s0 s

open Harness.Alloc in
set_option maxHeartbeats 32000000 in
/-- `0x22b8dc`: push one digit, growing the `Vec` first when it is full. -/
theorem emit (hgo : subroutine_ok Harness.Text.textProg 0x216818#64 growOneSpec)
    (s : State) (ptr w0 : BitVec 64) (ds : List Nat) (cap off0 g off a bits T k : Nat)
    (ha : a < 24) (hab : a ≤ bits) (hb8 : bits < a + 8) (hok : VecOk ptr ds.length cap off0 g off)
    (hdk : ds.length < k) (hk : k < 2 ^ 20) (hheap : off0 + 20 * k + 20 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b8dc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = ptr)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 ds.length)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 bits)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (T % 2 ^ 32))
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (2 ^ a - 1))
    (hnext : ∀ (s' : State) (ptr' : BitVec 64) (cap' g' off' : Nat),
      VecOk ptr' (ds.length + 1) cap' off0 g' off' →
      s'.pc = (if ds.length + 1 = k then 0x22b950#64 else 0x22b90c#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = ptr' →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (ds.length + 1) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (bits - a) →
      K_e s s' →
      SepWP Harness.Text.textProg target s'
        (VecMem s.sp ptr' (ds ++ [(T >>> (bits - a)) % 2 ^ a]) cap' off0 g' off' ∗
          ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 k) ∗
          ((s.sp + 688#64) ↦₆₄ BitVec.ofNat 64 (ds.length + 1)) ∗ stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VecMem s.sp ptr ds cap off0 g off ∗ ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 k) ∗
        ((s.sp + 688#64) ↦₆₄ w0) ∗ stackFrameAt s.sp 112 ∗ F) post := by
  have hcode := fpk16_hasCode
  obtain ⟨hlc, hcb, hoff12, hoff, hcase⟩ := hok
  have hcap : cap < 2 ^ 23 := by
    rcases hcase with ⟨hc, -⟩ | ⟨-, -, ho⟩ <;> omega
  have hoff0 : off0 ≤ off := by
    rcases hcase with ⟨-, -, ho, -⟩ | ⟨-, -, ho⟩ <;> omega
  have hbeq : (BitVec.ofNat 64 ds.length == BitVec.ofNat 64 cap) = decide (ds.length = cap) := by
    by_cases h : ds.length = cap
    · rw [h]; simp
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
      omega
  simp only [VecMem]
  wp_sym_steps 3
  try rw [hbeq]
  by_cases hfull : ds.length = cap
  · try simp only [hfull, decide_true, ite_true]
    wp_sym_steps 2
    have hfit : r4 off + 4 * ncOf cap ≤ 0x1000000 := by
      unfold r4 ncOf; split <;> omega
    refine sepWP_of_pre_eq ?_ (call_go hgo _ (s.sp + 672#64) ptr cap off (enc ds) (by simp [hfull])
      (by omega) (by omega) hfit
      (memRegion (ptr + BitVec.ofNat 64 (4 * cap)) (4 * cap - 4 * cap) ∗
        memRegion (0x244638#64 + BitVec.ofNat 64 off0) g ∗ ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 k) ∗
        ((s.sp + 688#64) ↦₆₄ w0) ∗ F)
      0x22b948#64 target post (by simp [wp_norm]) (by simp [wp_norm, hrun])
      (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
      (by simp [wp_norm]) ?_)
    · simp only [wp_norm, -reduceStackFrameAt, hfull]
      try rw [show s.sp + 672#64 + 8#64 = s.sp + 680#64 from by bv_omega]
      ac_rfl
    intro sf hpcf hrunf half hspf hcsf
    obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcsf
    simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
    simp only [wp_norm, -reduceStackFrameAt]
    try rw [show s.sp + 672#64 + 8#64 = s.sp + 680#64 from by bv_omega]
    wp_sym_steps 2
    have hnc : cap < ncOf cap := by unfold ncOf; split <;> omega
    have hnc' : ncOf cap ≤ 2 * cap + 4 := by unfold ncOf; split <;> omega
    have hnc2 : 2 * cap ≤ ncOf cap ∧ 4 ≤ ncOf cap := by unfold ncOf; split <;> omega
    refine sepWP_of_pre_eq ?_ (push_room _ (newPtr off) w0 ds (ncOf cap) a bits T k ha hab hb8
      (by omega) (by omega) (by omega)
      (((s.sp + 672#64) ↦₆₄ BitVec.ofNat 64 (ncOf cap)) ∗ ((s.sp + 680#64) ↦₆₄ newPtr off) ∗
        (ptr ↦ₛ enc ds) ∗ memRegion (0x244638#64 + BitVec.ofNat 64 off) (r4 off - off) ∗
        HeapAt (r4 off + 4 * ncOf cap) ∗ stackFrameAt s.sp 112 ∗
        memRegion (ptr + BitVec.ofNat 64 (4 * cap)) (4 * cap - 4 * cap) ∗
        memRegion (0x244638#64 + BitVec.ofNat 64 off0) g ∗ F)
      target post (by simp [wp_norm]) (by simp [wp_norm, hrunf])
      (by unfold State.spAligned at *; simpa [wp_norm, hspf] using hal) (by simp [wp_norm])
      (by simp [wp_norm, c20, hx20]) (by simp [wp_norm, c22, hx22]) (by simp [wp_norm, c23, hx23])
      (by simp [wp_norm, c27, hx27]) (by simp [wp_norm, c28, hx28]) ?_)
    · simp only [wp_norm, -reduceStackFrameAt, hfull, hspf]; ac_rfl
    intro s' hpc' hrun' hal' hsp' h20 h22 hk'
    have hsp2 : s'.sp = s.sp := by rw [hsp']; simp [wp_norm, hspf]
    refine SepWP.weaken_pre ?_ (hnext s' (newPtr off) (ncOf cap) (r4 off - off0)
      (r4 off + 4 * ncOf cap) ?_ hpc' hrun' hal' hsp2 ?_ h20 h22 ?_)
    · simp only [VecMem, List.length_append, List.length_singleton, wp_norm, -reduceStackFrameAt,
        hspf, Nat.sub_self, memRegion_zero, hfull]
      sep_frame_apply entails_frame_left (garbage_merge ptr ds cap off0 g off
        ⟨hlc, hcb, hoff12, hoff, hcase⟩ hfull)
      sep_entail
    · refine ⟨by omega, by omega, by unfold r4; omega, hfit, Or.inr ⟨by omega, ?_, by unfold r4; omega⟩⟩
      simp only [newPtr]; congr 2; unfold r4; omega
    · rw [hk'.1 8#5 (by simp)]; simp [wp_norm]
    · refine ⟨fun r hr => ?_, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> rw [hk'.1 _ (by simp)] <;>
          simp [wp_norm, c19, c21, c23, c24, c25, c26, c27, c28]
      · rw [hk'.2.1]; simp [wp_norm, cfp]
      · rw [hk'.2.2]; simp [wp_norm, cv]
  · try simp only [hfull, decide_false, ite_false, Bool.false_eq_true]
    refine sepWP_of_pre_eq ?_ (push_room _ ptr w0 ds cap a bits T k ha hab hb8 (by omega) (by omega)
      (by omega)
      (((s.sp + 672#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((s.sp + 680#64) ↦₆₄ ptr) ∗
        memRegion (0x244638#64 + BitVec.ofNat 64 off0) g ∗ HeapAt off ∗ stackFrameAt s.sp 112 ∗ F)
      target post (by simp [wp_norm]) (by simp [wp_norm, hrun])
      (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hx8])
      (by simp [wp_norm, hx20]) (by simp [wp_norm, hx22]) (by simp [wp_norm, hx23])
      (by simp [wp_norm, hx27]) (by simp [wp_norm, hx28]) ?_)
    · simp only [wp_norm]; ac_rfl
    · intro s' hpc' hrun' hal' hsp' h20 h22 hk'
      refine sepWP_of_pre_eq ?_ (hnext s' ptr cap g off ⟨by omega, by omega, hoff12, hoff, ?_⟩ hpc' hrun' hal'
        (by rw [hsp']; simp [wp_norm]) (by rw [hk'.1 8#5 (by simp)]; simp [wp_norm, hx8]) h20 h22
        (KeepRegs.trans ?_ (KeepRegs.mono ?_ hk')))
      · simp only [VecMem, List.length_append, List.length_singleton, hsp', wp_norm]; ac_rfl
      · rcases hcase with ⟨hc, -⟩ | h
        · omega
        · exact Or.inr h
      · refine ⟨fun r hr => ?_, ?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
        · simp [wp_norm]
        · simp [wp_norm]
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with h | h | h | h | h | h | h | h <;> simp [h]

end Harness.Shake.Fpk16
