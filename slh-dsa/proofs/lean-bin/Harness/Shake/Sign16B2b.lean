/-
`slh_sign_internal_with::<Shake, 16>`'s inlined `base_2b` (`0x22a6f8` to `0x22ac70`): the digits of
the message digest pushed into the `Vec<u32>` at `sp + 0x290`, grown by `RawVec::grow_one`. Ported
from the old `Sig16B2b` (same loop; `a` in `x26`, the byte count in `x27`, the digest in `x28`,
`k` in `x25`).
-/
import Harness.Shake.Sign16B2bLib
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.Sign16.B2

namespace Harness.Shake.Sign16

arm64_proof_prelude

/-- What the fill loop leaves alone. -/
abbrev K_gf (s0 s : State) : Prop :=
  KeepRegs [8#5, 9#5, 19#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s0 s

set_option maxHeartbeats 16000000 in
/-- One pass of the fill loop at `0x22a734`: one byte of the digest shifted into `total`. -/
theorem gfill_body (s : State) (md : BitVec 64) (bytes : List (BitVec 8)) (a inp bits t : Nat)
    (hi : inp < bytes.length) (hbl : bytes.length < 2 ^ 32) (hb : bits < a) (ha : a < 32)
    (ht : t < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a734#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 bytes.length)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 inp)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 bits)
    (hx27 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (hx29 : s.readReg64 (.gpr 28#5) = md)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 t)
    (hnext : ∀ s' : State, s'.pc = (if bits + 8 < a then 0x22a734#64 else 0x22a6f8#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (inp + 1) →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (bits + 8) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 ((t * 256 + bytes[inp].toNat) % 2 ^ 32) →
      K_gf s s' →
      SepWP Harness.Text.textProg target s' ((md ↦ₛ bytes) ∗ F) post) :
    SepWP Harness.Text.textProg target s ((md ↦ₛ bytes) ∗ F) post := by
  have hcode := sign16_hasCode
  have hne : (BitVec.ofNat 64 bytes.length == BitVec.ofNat 64 inp) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
  wp_sym_steps 2
  try simp only [hne, Bool.false_eq_true, ite_false]
  rw [pointsToBytes_focus md bytes inp 1 (by omega)]
  have hsl : ProofLib.ByteSlice.slice bytes inp 1 = [bytes[inp]] := by
    unfold ProofLib.ByteSlice.slice; rw [List.drop_eq_getElem_cons hi]; rfl
  rw [hsl, pointsToBytes_singleton]
  wp_sym_steps 1
  rw [← pointsToBytes_singleton, ← hsl, ← pointsToBytes_focus md bytes inp 1 (by omega)]
  wp_sym_steps 4
  rw [w32_of bits (by omega), w32_of a (by omega), orr8 _ t ht,
    show BitVec.ofNat 32 bits + 8#32 = BitVec.ofNat 32 (bits + 8) from by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
    w64_of32 (bits + 8) (by omega)]
  have hult : (BitVec.ofNat 32 (bits + 8)).ult (BitVec.ofNat 32 a) = decide (bits + 8 < a) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : bits + 8 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : a < 2 ^ 32)]
  have hk : K_gf s s := ⟨fun _ _ => rfl, rfl, rfl⟩
  by_cases hlt : bits + 8 < a
  · wp_sym_steps 1
    try simp only [hult, hlt, decide_true, ite_true]
    refine hnext _ (by simp [wp_norm, hlt]) (by simp [wp_norm, hrun])
      (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
      (by simp [wp_norm, add1]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
  · wp_sym_steps 2
    try simp only [hult, hlt, decide_false, ite_false, Bool.false_eq_true]
    refine hnext _ (by simp [wp_norm, hlt]) (by simp [wp_norm, hrun])
      (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
      (by simp [wp_norm, add1]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

set_option maxHeartbeats 8000000 in
/-- The fill loop from `0x22a734` to its exit at `0x22a6f8`, as `Spec.base2bFill`. -/
theorem gfill_loop (md : BitVec 64) (bytes : List (BitVec 8)) (a : Nat) (ha : a < 24)
    (hbl : bytes.length < 2 ^ 32) (m : Nat) :
    ∀ (inp bits total : Nat) (s : State) (F : SepProp) (target : BitVec 64)
      (post : State → SepProp → Prop),
    a - bits ≤ m → bits < a → inp + (a - bits + 7) / 8 ≤ bytes.length →
    s.pc = 0x22a734#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 bytes.length →
    s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 inp →
    s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 bits →
    s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a →
    s.readReg64 (.gpr 28#5) = md →
    s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (total % 2 ^ 32) →
    (∀ s' : State, s'.pc = 0x22a6f8#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (Spec.base2bFill bytes a inp bits total).1 →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (Spec.base2bFill bytes a inp bits total).2.1 →
      s'.readReg64 (.gpr 22#5) =
        BitVec.ofNat 64 ((Spec.base2bFill bytes a inp bits total).2.2 % 2 ^ 32) →
      K_gf s s' →
      SepWP Harness.Text.textProg target s' ((md ↦ₛ bytes) ∗ F) post) →
    SepWP Harness.Text.textProg target s ((md ↦ₛ bytes) ∗ F) post := by
  induction m with
  | zero => intro inp bits total s F target post hm hb; omega
  | succ m ih =>
    intro inp bits total s F target post hm hb hL hpc hrun hal hx0 hx20 hx21 hx27 hx29 hx22 hnext
    have hi : inp < bytes.length := by omega
    refine gfill_body s md bytes a inp bits (total % 2 ^ 32) hi hbl hb (by omega) (by omega) F target
      post hpc hrun hal hx0 hx20 hx21 hx27 hx29 hx22 ?_
    intro s1 hpc1 hrun1 hal1 hsp1 h20 h21 h22 hk1
    have hfe := fill_eq bytes a inp bits total hb
    have hget : bytes[inp]! = bytes[inp] := by simp [hi]
    have h22' : s1.readReg64 (.gpr 22#5) =
        BitVec.ofNat 64 ((total * 256 + bytes[inp]!.toNat) % 2 ^ 32) := by
      rw [h22, hget, show (total % 2 ^ 32 * 256 + bytes[inp].toNat) % 2 ^ 32 =
        (total * 256 + bytes[inp].toNat) % 2 ^ 32 from by omega]
    rw [hfe] at hnext
    by_cases hlt : bits + 8 < a
    · rw [if_pos hlt] at hpc1
      refine ih (inp + 1) (bits + 8) (total * 256 + bytes[inp]!.toNat) s1 F target post (by omega)
        hlt (by omega) hpc1 hrun1 hal1 (by rw [hk1.1 9#5 (by simp), hx0]) h20 h21
        (by rw [hk1.1 26#5 (by simp), hx27]) (by rw [hk1.1 28#5 (by simp), hx29]) h22' ?_
      intro s' hpc' hrun' hal' hsp' h20' h21' h22'' hk'
      exact hnext s' hpc' hrun' hal' (hsp'.trans hsp1) h20' h21' h22'' (hk1.trans hk')
    · rw [if_neg hlt] at hpc1
      have hd := fill_done bytes a (inp + 1) (bits + 8) (total * 256 + bytes[inp]!.toNat) hlt
      rw [hd] at hnext
      exact hnext s1 hpc1 hrun1 hal1 hsp1 h20 h21 h22' hk1

/-- What the fill (header included) leaves alone. -/
abbrev K_gh (s0 s : State) : Prop :=
  KeepRegs [8#5, 19#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s0 s

theorem K_gf.to_gh {a b : State} (h : K_gf a b) : K_gh a b :=
  KeepRegs.mono (by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h | h | h | h | h | h | h | h <;> simp [h]) h

set_option maxHeartbeats 16000000 in
/-- The loop header at `0x22a724`: fill until `bits ≥ a`, arriving at the digit gstore `0x22a6f8`. -/
theorem gfill_hdr (md : BitVec 64) (bytes : List (BitVec 8)) (a : Nat) (ha : a < 24)
    (hbl : bytes.length < 2 ^ 32) (inp bits total : Nat) (s : State) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hbits : bits < a + 8) (hL : inp + (a - bits + 7) / 8 ≤ bytes.length)
    (hpc : s.pc = 0x22a724#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 inp)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 bits)
    (hx27 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (hx26 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 bytes.length)
    (hx29 : s.readReg64 (.gpr 28#5) = md)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (total % 2 ^ 32))
    (hnext : ∀ s' : State, s'.pc = 0x22a6f8#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (Spec.base2bFill bytes a inp bits total).1 →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (Spec.base2bFill bytes a inp bits total).2.1 →
      s'.readReg64 (.gpr 22#5) =
        BitVec.ofNat 64 ((Spec.base2bFill bytes a inp bits total).2.2 % 2 ^ 32) →
      K_gh s s' →
      SepWP Harness.Text.textProg target s' ((md ↦ₛ bytes) ∗ F) post) :
    SepWP Harness.Text.textProg target s ((md ↦ₛ bytes) ∗ F) post := by
  have hcode := sign16_hasCode
  wp_sym_steps 1
  rw [w32_of bits (by omega), w32_of a (by omega)]
  have hule : (BitVec.ofNat 32 a).ule (BitVec.ofNat 32 bits) = decide (a ≤ bits) := by
    simp only [BitVec.ule, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : bits < 2 ^ 32), Nat.mod_eq_of_lt (by omega : a < 2 ^ 32)]
  have hhi : (BitVec.ofNat 64 bytes.length).ult (BitVec.ofNat 64 inp) = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt]
    rw [Nat.mod_eq_of_lt (by omega : bytes.length < 2 ^ 64), Nat.mod_eq_of_lt (by omega : inp < 2 ^ 64)]
    omega
  by_cases hb : bits < a
  · have hn : decide (a ≤ bits) = false := by simp; omega
    wp_sym_steps 1
    try simp only [hule, hn, Bool.false_eq_true, ite_false]
    wp_sym_steps 2
    try simp only [hhi, Bool.false_eq_true, ite_false, Bool.and_false]
    refine gfill_loop md bytes a ha hbl (a - bits) inp bits total _ F target post (Nat.le_refl _) hb hL
      (by simp [wp_norm]) (by simp [wp_norm, hrun])
      (by unfold State.spAligned at *; simpa [wp_norm] using hal)
      ?_ (by simp [wp_norm, hx20]) (by simp [wp_norm, hx21]) (by simp [wp_norm, hx27])
      (by simp [wp_norm, hx29]) (by simp [wp_norm, hx22]) ?_
    · simp [wp_norm, hx26, hx20, hhi]
    · intro s' hpc' hrun' hal' hsp' h20 h21 h22 hk
      refine hnext s' hpc' hrun' hal' (by rw [hsp']; simp [wp_norm]) h20 h21 h22
        (KeepRegs.trans ?_ (K_gf.to_gh hk))
      refine ⟨fun r hr => ?_, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
      · simp [wp_norm]
      · simp [wp_norm]
  · have hy : decide (a ≤ bits) = true := by simp; omega
    wp_sym_steps 1
    try simp only [hule, hy, ite_true]
    have hd := fill_done bytes a inp bits total hb
    rw [hd] at hnext
    refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
      (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
      (by simp [wp_norm, hx20]) (by simp [wp_norm, hx21]) (by simp [wp_norm, hx22]) ?_
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]


/-- What the gstore leaves alone. -/
abbrev K_gs (s0 s : State) : Prop :=
  KeepRegs [8#5, 20#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s0 s

set_option maxHeartbeats 16000000 in
/-- `0x22a704`: `bits -= a`, gstore the digit `(total >> bits) & mask` at `ptr[len]`, `len += 1`,
and leave when `len = k`. -/
theorem gstore (s : State) (ptr w0 : BitVec 64) (w1 : BitVec 32) (a bits len T k : Nat)
    (ha : a < 24) (hab : a ≤ bits) (hb8 : bits < a + 8) (hlen : len < 2 ^ 28) (hk : k < 2 ^ 28)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a704#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = ptr)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 len)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 bits)
    (hx27 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (T % 2 ^ 32))
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (2 ^ a - 1))
    (hx28 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 k)
    (hnext : ∀ s' : State, s'.pc = (if len + 1 = k then 0x22ac70#64 else 0x22a724#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (len + 1) →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (bits - a) →
      K_gs s s' →
      SepWP Harness.Text.textProg target s'
        (((ptr + BitVec.ofNat 64 (4 * len)) ↦₃₂ BitVec.ofNat 32 ((T >>> (bits - a)) % 2 ^ a)) ∗
          ((s.sp + 672#64) ↦₆₄ BitVec.ofNat 64 (len + 1)) ∗
          F) post) :
    SepWP Harness.Text.textProg target s
      (((ptr + BitVec.ofNat 64 (4 * len)) ↦₃₂ w1) ∗
        ((s.sp + 672#64) ↦₆₄ w0) ∗ F) post := by
  have hcode := sign16_hasCode
  rw [← shl2 len (by omega)]
  wp_sym_steps 8
  rw [digit_eq T bits a ha hab hb8, shl2 len (by omega), add1]
  have hbeq : (BitVec.ofNat 64 (len + 1) == BitVec.ofNat 64 k) = decide (len + 1 = k) := by
    by_cases h : len + 1 = k
    · subst h; simp
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
      omega
  rw [hbeq]
  refine hnext _ (by by_cases h : len + 1 = k <;> simp [wp_norm, h]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by
      simp only [wp_norm]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow]; omega) ?_
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]


set_option maxHeartbeats 16000000 in
/-- `0x22a704` with room in the buffer: the digit appended to the encoded `Vec`. -/
theorem gpush_room (s : State) (ptr w0 : BitVec 64) (ds : List Nat) (cap a bits T k : Nat)
    (ha : a < 24) (hab : a ≤ bits) (hb8 : bits < a + 8) (hlt : ds.length < cap)
    (hcap : cap < 2 ^ 28) (hk : k < 2 ^ 28)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a704#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = ptr)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 ds.length)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 bits)
    (hx27 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (T % 2 ^ 32))
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (2 ^ a - 1))
    (hx28 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 k)
    (hnext : ∀ s' : State, s'.pc = (if ds.length + 1 = k then 0x22ac70#64 else 0x22a724#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (ds.length + 1) →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (bits - a) →
      K_gs s s' →
      SepWP Harness.Text.textProg target s'
        ((ptr ↦ₛ enc (ds ++ [(T >>> (bits - a)) % 2 ^ a])) ∗
          memRegion (ptr + BitVec.ofNat 64 (4 * (ds.length + 1))) (4 * cap - 4 * (ds.length + 1)) ∗
          ((s.sp + 672#64) ↦₆₄ BitVec.ofNat 64 (ds.length + 1)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((ptr ↦ₛ enc ds) ∗ memRegion (ptr + BitVec.ofNat 64 (4 * ds.length)) (4 * cap - 4 * ds.length) ∗
        ((s.sp + 672#64) ↦₆₄ w0) ∗ F) post := by
  rw [memRegion_split' (n := 4) (k := 4 * cap - 4 * (ds.length + 1))
    (b' := ptr + BitVec.ofNat 64 (4 * (ds.length + 1))) (by omega) (addr4 ptr _) (by omega)]
  refine SepWP.weaken_pre (Entails.trans (Entails.of_eq (by
      rw [show ∀ A B C E G : SepProp, A ∗ (B ∗ C) ∗ E ∗ G = B ∗ (E ∗ A ∗ C ∗ G) from by
        intro A B C E G; ac_rfl]))
    (mem4_cell _ _)) ?_
  refine SepWP.exists_elim fun w1 => ?_
  refine gstore s ptr w0 w1 a bits ds.length T k ha hab hb8 (by omega) hk _ target post hpc hrun hal
    hx8 hx19 hx21 hx27 hx22 hx23 hx28 ?_
  intro s' hpc' hrun' hal' hsp' h19 h21 hk'
  refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' hsp' h19 h21 hk')
  rw [enc_snoc, pointsToBytes_append, enc_length, ← pointsTo32_eq_pointsToBytes]
  ac_rfl


open Harness.Alloc in
/-- The `Vec<u32>` at `sp + 0x140`, its buffer and the bump arena from `off0`: the garbage of
earlier buffers (`g` bytes), then the live buffer, then the free tail. -/
abbrev VecMemS (sp ptr : BitVec 64) (ds : List Nat) (cap off0 g off : Nat) : SepProp :=
  ((sp + 656#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((sp + 664#64) ↦₆₄ ptr) ∗
  (ptr ↦ₛ enc ds) ∗ memRegion (ptr + BitVec.ofNat 64 (4 * ds.length)) (4 * cap - 4 * ds.length) ∗
  memRegion (0x244638#64 + BitVec.ofNat 64 off0) g ∗ HeapAt off


/-- What `gemit` leaves alone. -/
abbrev K_ge (s0 s : State) : Prop :=
  KeepRegs [20#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s0 s

open Harness.Alloc in
set_option maxHeartbeats 32000000 in
/-- `0x22a6f8`: push one digit, growing the `Vec` first when it is full. -/
theorem gemit (hgo : subroutine_ok Harness.Text.textProg 0x216818#64 growOneSpec)
    (s : State) (ptr w0 : BitVec 64) (ds : List Nat) (cap off0 g off a bits T k : Nat)
    (ha : a < 24) (hab : a ≤ bits) (hb8 : bits < a + 8) (hok : VecOk ptr ds.length cap off0 g off)
    (hdk : ds.length < k) (hk : k < 2 ^ 20) (hheap : off0 + 20 * k + 20 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a6f8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = ptr)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 ds.length)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 bits)
    (hx27 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (T % 2 ^ 32))
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (2 ^ a - 1))
    (hx28 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 k)
    (hnext : ∀ (s' : State) (ptr' : BitVec 64) (cap' g' off' : Nat),
      VecOk ptr' (ds.length + 1) cap' off0 g' off' →
      s'.pc = (if ds.length + 1 = k then 0x22ac70#64 else 0x22a724#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = ptr' →
      s'.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (ds.length + 1) →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (bits - a) →
      K_ge s s' →
      SepWP Harness.Text.textProg target s'
        (VecMemS s.sp ptr' (ds ++ [(T >>> (bits - a)) % 2 ^ a]) cap' off0 g' off' ∗
          ((s.sp + 672#64) ↦₆₄ BitVec.ofNat 64 (ds.length + 1)) ∗ stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VecMemS s.sp ptr ds cap off0 g off ∗ ((s.sp + 672#64) ↦₆₄ w0) ∗ stackFrameAt s.sp 112 ∗ F) post := by
  have hcode := sign16_hasCode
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
  simp only [VecMemS]
  wp_sym_steps 3
  try rw [hbeq]
  by_cases hfull : ds.length = cap
  · try simp only [hfull, decide_true, ite_true]
    wp_sym_steps 2
    have hfit : r4 off + 4 * ncOf cap ≤ 0x1000000 := by
      unfold r4 ncOf; split <;> omega
    refine sepWP_of_pre_eq ?_ (call_go hgo _ (s.sp + 656#64) ptr cap off (enc ds) (by simp [hfull])
      (by omega) (by omega) hfit
      (memRegion (ptr + BitVec.ofNat 64 (4 * cap)) (4 * cap - 4 * cap) ∗
        memRegion (0x244638#64 + BitVec.ofNat 64 off0) g ∗ ((s.sp + 672#64) ↦₆₄ w0) ∗ F)
      0x22a760#64 target post (by simp [wp_norm]) (by simp [wp_norm, hrun])
      (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
      (by simp [wp_norm]) ?_)
    · simp only [wp_norm, -reduceStackFrameAt, hfull]
      try rw [show s.sp + 656#64 + 8#64 = s.sp + 664#64 from by bv_omega]
      ac_rfl
    intro sf hpcf hrunf half hspf hcsf
    obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcsf
    simp only [wp_norm] at hspf c25 c19 c20 c21 c27 c24 c26 cfp c22 c23 cfp cv
    simp only [wp_norm, -reduceStackFrameAt]
    try rw [show s.sp + 656#64 + 8#64 = s.sp + 664#64 from by bv_omega]
    wp_sym_steps 2
    have hnc : cap < ncOf cap := by unfold ncOf; split <;> omega
    have hnc' : ncOf cap ≤ 2 * cap + 4 := by unfold ncOf; split <;> omega
    have hnc2 : 2 * cap ≤ ncOf cap ∧ 4 ≤ ncOf cap := by unfold ncOf; split <;> omega
    refine sepWP_of_pre_eq ?_ (gpush_room _ (newPtr off) w0 ds (ncOf cap) a bits T k ha hab hb8
      (by omega) (by omega) (by omega)
      (((s.sp + 656#64) ↦₆₄ BitVec.ofNat 64 (ncOf cap)) ∗ ((s.sp + 664#64) ↦₆₄ newPtr off) ∗
        (ptr ↦ₛ enc ds) ∗ memRegion (0x244638#64 + BitVec.ofNat 64 off) (r4 off - off) ∗
        HeapAt (r4 off + 4 * ncOf cap) ∗ stackFrameAt s.sp 112 ∗
        memRegion (ptr + BitVec.ofNat 64 (4 * cap)) (4 * cap - 4 * cap) ∗
        memRegion (0x244638#64 + BitVec.ofNat 64 off0) g ∗ F)
      target post (by simp [wp_norm]) (by simp [wp_norm, hrunf])
      (by unfold State.spAligned at *; simpa [wp_norm, hspf] using hal) (by simp [wp_norm])
      (by simp [wp_norm, c19, hx19]) (by simp [wp_norm, c21, hx21]) (by simp [wp_norm, c26, hx27])
      (by simp [wp_norm, c22, hx22]) (by simp [wp_norm, c23, hx23]) (by simp [wp_norm, c25, hx28]) ?_)
    · simp only [wp_norm, -reduceStackFrameAt, hfull, hspf]; ac_rfl
    intro s' hpc' hrun' hal' hsp' h19 h21 hk'
    have hsp2 : s'.sp = s.sp := by rw [hsp']; simp [wp_norm, hspf]
    refine SepWP.weaken_pre ?_ (hnext s' (newPtr off) (ncOf cap) (r4 off - off0)
      (r4 off + 4 * ncOf cap) ?_ hpc' hrun' hal' hsp2 ?_ h19 h21 ?_)
    · simp only [VecMemS, List.length_append, List.length_singleton, wp_norm, -reduceStackFrameAt,
        hspf, Nat.sub_self, memRegion_zero, hfull]
      sep_frame_apply entails_frame_left (garbage_merge ptr ds cap off0 g off
        ⟨hlc, hcb, hoff12, hoff, hcase⟩ hfull)
      sep_entail
    · refine ⟨by omega, by omega, by unfold r4; omega, hfit, Or.inr ⟨by omega, ?_, by unfold r4; omega⟩⟩
      simp only [newPtr]; congr 2; unfold r4; omega
    · rw [hk'.1 8#5 (by simp)]; simp [wp_norm]
    · refine ⟨fun r hr => ?_, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> rw [hk'.1 _ (by simp)] <;>
          simp [wp_norm, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp]
      · rw [hk'.2.1]; simp [wp_norm, cfp]
      · rw [hk'.2.2]; simp [wp_norm, cv]
  · try simp only [hfull, decide_false, ite_false, Bool.false_eq_true]
    refine sepWP_of_pre_eq ?_ (gpush_room _ ptr w0 ds cap a bits T k ha hab hb8 (by omega) (by omega)
      (by omega)
      (((s.sp + 656#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((s.sp + 664#64) ↦₆₄ ptr) ∗
        memRegion (0x244638#64 + BitVec.ofNat 64 off0) g ∗ HeapAt off ∗ stackFrameAt s.sp 112 ∗ F)
      target post (by simp [wp_norm]) (by simp [wp_norm, hrun])
      (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hx8])
      (by simp [wp_norm, hx19]) (by simp [wp_norm, hx21]) (by simp [wp_norm, hx27])
      (by simp [wp_norm, hx22]) (by simp [wp_norm, hx23]) (by simp [wp_norm, hx28]) ?_)
    · simp only [wp_norm]; ac_rfl
    · intro s' hpc' hrun' hal' hsp' h19 h21 hk'
      refine sepWP_of_pre_eq ?_ (hnext s' ptr cap g off ⟨by omega, by omega, hoff12, hoff, ?_⟩ hpc' hrun' hal'
        (by rw [hsp']; simp [wp_norm]) (by rw [hk'.1 8#5 (by simp)]; simp [wp_norm, hx8]) h19 h21
        (KeepRegs.trans ?_ (KeepRegs.mono ?_ hk')))
      · simp only [VecMemS, List.length_append, List.length_singleton, hsp', wp_norm]; ac_rfl
      · rcases hcase with ⟨hc, -⟩ | h
        · omega
        · exact Or.inr h
      · refine ⟨fun r hr => ?_, ?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
        · simp [wp_norm]
        · simp [wp_norm]
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with h | h | h | h | h | h | h | h | h <;> simp [h]


/-- What the `base_2b` loop leaves alone. -/
abbrev K_gl (s0 s : State) : Prop := KeepRegs [23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s0 s

theorem mem_gh_gl : ∀ r ∈ [23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5],
    r ∈ [8#5, 19#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] := by
  intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with h | h | h | h | h | h | h <;> simp [h]

theorem mem_ge_gl : ∀ r ∈ [23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5],
    r ∈ [20#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] := by
  intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with h | h | h | h | h | h | h <;> simp [h]

open Harness.Alloc in
set_option maxHeartbeats 16000000 in
/-- The `base_2b` loop from its header `0x22a724`, `r` digits still to produce. -/
theorem gb2b_loop (hgo : subroutine_ok Harness.Text.textProg 0x216818#64 growOneSpec)
    (md : BitVec 64) (bytes : List (BitVec 8)) (a k off0 : Nat) (ha : a < 24) (ha0 : 0 < a)
    (hbl : bytes.length < 2 ^ 32) (hk : k < 2 ^ 20) (hheap : off0 + 20 * k + 20 ≤ 0x1000000)
    (hL : (a * k + 7) / 8 ≤ bytes.length) (r : Nat) :
    ∀ (ds : List Nat) (inp bits total : Nat) (s : State) (ptr w0 : BitVec 64) (cap g off : Nat)
      (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    ds.length + r = k → 0 < r → VecOk ptr ds.length cap off0 g off → bits < a + 8 →
    8 * inp = a * ds.length + bits →
    s.pc = 0x22a724#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 8#5) = ptr →
    s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 ds.length →
    s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 inp →
    s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 bits →
    s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a →
    s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 bytes.length →
    s.readReg64 (.gpr 28#5) = md →
    s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (total % 2 ^ 32) →
    s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (2 ^ a - 1) →
    s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 k →
    (∀ (s' : State) (ptr' : BitVec 64) (cap' g' off' : Nat),
      VecOk ptr' k cap' off0 g' off' →
      s'.pc = 0x22ac70#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = ptr' → K_gl s s' →
      SepWP Harness.Text.textProg target s'
        (VecMemS s.sp ptr' (ds ++ Spec.base2bGo bytes a r inp bits total) cap' off0 g' off' ∗
          ((s.sp + 672#64) ↦₆₄ BitVec.ofNat 64 k) ∗
          stackFrameAt s.sp 112 ∗ (md ↦ₛ bytes) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (VecMemS s.sp ptr ds cap off0 g off ∗ ((s.sp + 672#64) ↦₆₄ w0) ∗ stackFrameAt s.sp 112 ∗ (md ↦ₛ bytes) ∗ F) post := by
  induction r with
  | zero => intro ds inp bits total s ptr w0 cap g off F target post hr h0; omega
  | succ r ih =>
    intro ds inp bits total s ptr w0 cap g off F target post hr _ hok hbits hinv hpc hrun hal
      hx8 hx19 hx20 hx21 hx27 hx26 hx29 hx22 hx23 hx28 hnext
    rw [go_succ] at hnext
    have hA : a * ds.length + a ≤ a * k := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left a (by omega)
    have hP : 8 * ((a * k + 7) / 8) ≤ a * k + 7 := Nat.mul_div_le _ _
    refine sepWP_of_pre_eq ?_ (gfill_hdr md bytes a ha hbl inp bits total s
      (VecMemS s.sp ptr ds cap off0 g off ∗ ((s.sp + 672#64) ↦₆₄ w0) ∗ stackFrameAt s.sp 112 ∗ F)
      target post hbits (by omega) hpc hrun hal hx20 hx21 hx27 hx26 hx29 hx22 ?_)
    · ac_rfl
    intro s1 hpc1 hrun1 hal1 hsp1 h20 h21 h22 hk1
    obtain ⟨hab, hb8, hfe⟩ := fill_spec bytes a (a - bits) inp bits total (Nat.le_refl _) hbits
    refine sepWP_of_pre_eq ?_ (gemit hgo s1 ptr w0 ds cap off0 g off a
      (Spec.base2bFill bytes a inp bits total).2.1 (Spec.base2bFill bytes a inp bits total).2.2 k
      ha hab hb8 hok (by omega) hk hheap ((md ↦ₛ bytes) ∗ F) target post hpc1 hrun1 hal1
      (by rw [hk1.1 8#5 (by simp), hx8]) (by rw [hk1.1 19#5 (by simp), hx19]) h21
      (by rw [hk1.1 26#5 (by simp), hx27]) h22 (by rw [hk1.1 23#5 (by simp), hx23])
      (by rw [hk1.1 25#5 (by simp), hx28]) ?_)
    · rw [hsp1]; ac_rfl
    intro s2 ptr' cap' g' off' hok' hpc2 hrun2 hal2 hsp2 h8 h19 h21' hk2
    have hk12 : K_gl s s2 := (KeepRegs.mono mem_gh_gl hk1).trans (KeepRegs.mono mem_ge_gl hk2)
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
        hpc2 hrun2 hal2 h8 (by simpa using h19)
        (by rw [hk2.1 20#5 (by simp), h20]) h21'
        (by rw [hk2.1 26#5 (by simp), hk1.1 26#5 (by simp), hx27])
        (by rw [hk2.1 27#5 (by simp), hk1.1 27#5 (by simp), hx26])
        (by rw [hk2.1 28#5 (by simp), hk1.1 28#5 (by simp), hx29])
        (by rw [hk2.1 22#5 (by simp), h22])
        (by rw [hk2.1 23#5 (by simp), hk1.1 23#5 (by simp), hx23])
        (by rw [hk2.1 25#5 (by simp), hk1.1 25#5 (by simp), hx28]) ?_)
      · rw [hsp2, hsp1]; try simp only [List.length_append, List.length_singleton]
      · intro s' ptr'' cap'' g'' off'' hok'' hpc' hrun' hal' hsp' h8' hk'
        refine sepWP_of_pre_eq ?_ (hnext s' ptr'' cap'' g'' off'' hok'' hpc' hrun' hal'
          (hsp'.trans (hsp2.trans hsp1)) h8' (hk12.trans hk'))
        rw [hsp2, hsp1]; try simp only [List.append_assoc, List.singleton_append]

end Harness.Shake.Sign16
