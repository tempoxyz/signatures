/-
`fors_pk_from_sig::<32>`'s inlined `base_2b` (`0x230a3c` to `0x230b00`): the digits of the message
digest pushed into a `Vec<u32>` grown by `RawVec::grow_one`. This file: the inner `while bits < a`
fill loop, as `Spec.base2bFill`.
-/
import Harness.Shake.Fpk32Code
import Harness.MemOps
import Harness.Keep
import Harness.Sponge.Finish
import Spec.SlhDsa
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps

namespace Harness.Shake.Fpk32

arm64_proof_prelude

theorem w32_add (x k : Nat) (h : x + k < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 x) + BitVec.ofNat 32 k = BitVec.ofNat 32 (x + k) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem w32_of (x : Nat) (h : x < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 x) = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem w64_of32 (x : Nat) (h : x < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem orr8 (byte : BitVec 8) (t : Nat) (ht : t < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.zeroExtend 64 byte) |||
      BitVec.setWidth 32 (BitVec.ofNat 64 t) <<< 8) =
    BitVec.ofNat 64 ((t * 256 + byte.toNat) % 2 ^ 32) := by
  have hb := byte.isLt
  have h1 : BitVec.setWidth 32 (BitVec.ofNat 64 t) <<< 8 = BitVec.ofNat 32 ((t % 2 ^ 24) <<< 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have h2 : BitVec.setWidth 32 (BitVec.zeroExtend 64 byte) = BitVec.ofNat 32 byte.toNat := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [h1, h2]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := byte.toNat) (by omega),
    Nat.mod_eq_of_lt (a := (t % 2 ^ 24) <<< 8) (by rw [Nat.shiftLeft_eq]; omega),
    Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : byte.toNat < 2 ^ 8), Nat.shiftLeft_eq]
  omega

theorem add1 (n : Nat) : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem fill_eq (x : List (BitVec 8)) (b inp bits total : Nat) (h : bits < b) :
    Spec.base2bFill x b inp bits total = Spec.base2bFill x b (inp + 1) (bits + 8) (total * 256 + x[inp]!.toNat) := by
  rw [Spec.base2bFill, if_pos h, Nat.shiftLeft_eq]

theorem fill_done (x : List (BitVec 8)) (b inp bits total : Nat) (h : ¬ bits < b) :
    Spec.base2bFill x b inp bits total = (inp, bits, total) := by
  rw [Spec.base2bFill, if_neg h]

/-- What the fill loop leaves alone. -/
abbrev K_f (s0 s : State) : Prop :=
  KeepRegs [8#5, 9#5, 19#5, 20#5, 23#5, 24#5, 25#5, 26#5, 27#5, 29#5] s0 s

set_option maxHeartbeats 16000000 in
/-- One pass of the fill loop at `0x230ac8`: one byte of the digest shifted into `total`. -/
theorem fill_body (s : State) (md : BitVec 64) (bytes : List (BitVec 8)) (a inp bits t : Nat)
    (hi : inp < bytes.length) (hbl : bytes.length < 2 ^ 32) (hb : bits < a) (ha : a < 32)
    (ht : t < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x230ac8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx9 : s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 bytes.length)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 inp)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 bits)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (hx26 : s.readReg64 (.gpr 26#5) = md)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 t)
    (hnext : ∀ s' : State, s'.pc = (if bits + 8 < a then 0x230ac8#64 else 0x230a8c#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (inp + 1) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (bits + 8) →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 ((t * 256 + bytes[inp].toNat) % 2 ^ 32) →
      K_f s s' →
      SepWP Harness.Text.textProg target s' ((md ↦ₛ bytes) ∗ F) post) :
    SepWP Harness.Text.textProg target s ((md ↦ₛ bytes) ∗ F) post := by
  have hcode := fpk32_hasCode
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
  have hk : K_f s s := ⟨fun _ _ => rfl, rfl, rfl⟩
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
/-- The fill loop from `0x230ac8` to its exit at `0x230a8c`, as `Spec.base2bFill`. -/
theorem fill_loop (md : BitVec 64) (bytes : List (BitVec 8)) (a : Nat) (ha : a < 24)
    (hbl : bytes.length < 2 ^ 32) (m : Nat) :
    ∀ (inp bits total : Nat) (s : State) (F : SepProp) (target : BitVec 64)
      (post : State → SepProp → Prop),
    a - bits ≤ m → bits < a → inp + (a - bits + 7) / 8 ≤ bytes.length →
    s.pc = 0x230ac8#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 bytes.length →
    s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 inp →
    s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 bits →
    s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a →
    s.readReg64 (.gpr 26#5) = md →
    s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (total % 2 ^ 32) →
    (∀ s' : State, s'.pc = 0x230a8c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (Spec.base2bFill bytes a inp bits total).1 →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (Spec.base2bFill bytes a inp bits total).2.1 →
      s'.readReg64 (.gpr 28#5) =
        BitVec.ofNat 64 ((Spec.base2bFill bytes a inp bits total).2.2 % 2 ^ 32) →
      K_f s s' →
      SepWP Harness.Text.textProg target s' ((md ↦ₛ bytes) ∗ F) post) →
    SepWP Harness.Text.textProg target s ((md ↦ₛ bytes) ∗ F) post := by
  induction m with
  | zero => intro inp bits total s F target post hm hb; omega
  | succ m ih =>
    intro inp bits total s F target post hm hb hL hpc hrun hal hx9 hx21 hx22 hx23 hx26 hx28 hnext
    have hi : inp < bytes.length := by omega
    refine fill_body s md bytes a inp bits (total % 2 ^ 32) hi hbl hb (by omega) (by omega) F target
      post hpc hrun hal hx9 hx21 hx22 hx23 hx26 hx28 ?_
    intro s1 hpc1 hrun1 hal1 hsp1 h21 h22 h28 hk1
    have hfe := fill_eq bytes a inp bits total hb
    have hget : bytes[inp]! = bytes[inp] := by simp [hi]
    have h28' : s1.readReg64 (.gpr 28#5) =
        BitVec.ofNat 64 ((total * 256 + bytes[inp]!.toNat) % 2 ^ 32) := by
      rw [h28, hget, show (total % 2 ^ 32 * 256 + bytes[inp].toNat) % 2 ^ 32 =
        (total * 256 + bytes[inp].toNat) % 2 ^ 32 from by omega]
    rw [hfe] at hnext
    by_cases hlt : bits + 8 < a
    · rw [if_pos hlt] at hpc1
      refine ih (inp + 1) (bits + 8) (total * 256 + bytes[inp]!.toNat) s1 F target post (by omega)
        hlt (by omega) hpc1 hrun1 hal1 (by rw [hk1.1 9#5 (by simp), hx9]) h21 h22
        (by rw [hk1.1 23#5 (by simp), hx23]) (by rw [hk1.1 26#5 (by simp), hx26]) h28' ?_
      intro s' hpc' hrun' hal' hsp' h21' h22' h28'' hk'
      exact hnext s' hpc' hrun' hal' (hsp'.trans hsp1) h21' h22' h28'' (hk1.trans hk')
    · rw [if_neg hlt] at hpc1
      have hd := fill_done bytes a (inp + 1) (bits + 8) (total * 256 + bytes[inp]!.toNat) hlt
      rw [hd] at hnext
      exact hnext s1 hpc1 hrun1 hal1 hsp1 h21 h22 h28' hk1

/-- What the fill (header included) leaves alone. -/
abbrev K_h (s0 s : State) : Prop :=
  KeepRegs [8#5, 19#5, 20#5, 23#5, 24#5, 25#5, 26#5, 27#5, 29#5] s0 s

theorem K_f.to_h {a b : State} (h : K_f a b) : K_h a b :=
  KeepRegs.mono (by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h | h | h | h | h | h | h | h <;> simp [h]) h

set_option maxHeartbeats 16000000 in
/-- The loop header at `0x230ab8`: fill until `bits ≥ a`, arriving at the digit store `0x230a8c`. -/
theorem fill_hdr (md : BitVec 64) (bytes : List (BitVec 8)) (a : Nat) (ha : a < 24)
    (hbl : bytes.length < 2 ^ 32) (inp bits total : Nat) (s : State) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hbits : bits < a + 8) (hL : inp + (a - bits + 7) / 8 ≤ bytes.length)
    (hpc : s.pc = 0x230ab8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 inp)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 bits)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 bytes.length)
    (hx26 : s.readReg64 (.gpr 26#5) = md)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (total % 2 ^ 32))
    (hnext : ∀ s' : State, s'.pc = 0x230a8c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (Spec.base2bFill bytes a inp bits total).1 →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (Spec.base2bFill bytes a inp bits total).2.1 →
      s'.readReg64 (.gpr 28#5) =
        BitVec.ofNat 64 ((Spec.base2bFill bytes a inp bits total).2.2 % 2 ^ 32) →
      K_h s s' →
      SepWP Harness.Text.textProg target s' ((md ↦ₛ bytes) ∗ F) post) :
    SepWP Harness.Text.textProg target s ((md ↦ₛ bytes) ∗ F) post := by
  have hcode := fpk32_hasCode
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
    refine fill_loop md bytes a ha hbl (a - bits) inp bits total _ F target post (Nat.le_refl _) hb hL
      (by simp [wp_norm]) (by simp [wp_norm, hrun])
      (by unfold State.spAligned at *; simpa [wp_norm] using hal)
      ?_ (by simp [wp_norm, hx21]) (by simp [wp_norm, hx22]) (by simp [wp_norm, hx23])
      (by simp [wp_norm, hx26]) (by simp [wp_norm, hx28]) ?_
    · simp [wp_norm, hx25, hx21, hhi]
    · intro s' hpc' hrun' hal' hsp' h21 h22 h28 hk
      refine hnext s' hpc' hrun' hal' (by rw [hsp']; simp [wp_norm]) h21 h22 h28
        (KeepRegs.trans ?_ (K_f.to_h hk))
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
      (by simp [wp_norm, hx21]) (by simp [wp_norm, hx22]) (by simp [wp_norm, hx28]) ?_
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

/-! ## The digit store (`0x230a98`) -/

theorem digit_nat (T k a : Nat) (h : k + a ≤ 32) : T % 2 ^ 32 / 2 ^ k % 2 ^ a = T / 2 ^ k % 2 ^ a := by
  have h32 : 2 ^ 32 = 2 ^ k * 2 ^ (32 - k) := by rw [← Nat.pow_add]; congr 1; omega
  rw [h32, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact Nat.pow_dvd_pow 2 (by omega)

theorem pow_lt32 (a : Nat) (ha : a < 32) : 2 ^ a - 1 < 2 ^ 32 := by
  have := Nat.pow_lt_pow_right (by decide : 1 < 2) ha; omega

theorem digit_eq (T bits a : Nat) (ha : a < 24) (hab : a ≤ bits) (hb8 : bits < a + 8) :
    BitVec.setWidth 32 (BitVec.ofNat 64 (T % 2 ^ 32)) >>>
        ((BitVec.setWidth 32 (BitVec.ofNat 64 bits) - BitVec.setWidth 32 (BitVec.ofNat 64 a)).toNat % 32) &&&
      BitVec.setWidth 32 (BitVec.ofNat 64 (2 ^ a - 1)) =
    BitVec.ofNat 32 ((T >>> (bits - a)) % 2 ^ a) := by
  rw [w32_of bits (by omega), w32_of a (by omega), w32_of (T % 2 ^ 32) (by omega),
    w32_of (2 ^ a - 1) (pow_lt32 a (by omega))]
  have hsub : (BitVec.ofNat 32 bits - BitVec.ofNat 32 a).toNat % 32 = bits - a := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  rw [hsub]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (pow_lt32 a (by omega)), Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.mod_mod, digit_nat T (bits - a) a (by omega)]
  have h1 : T / 2 ^ (bits - a) % 2 ^ a < 2 ^ a := Nat.mod_lt _ (Nat.two_pow_pos a)
  have h2 : 2 ^ a ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.mod_eq_of_lt (by omega)).symm

theorem sub32 (bits a : Nat) (hab : a ≤ bits) (hb : bits < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 bits) - BitVec.setWidth 32 (BitVec.ofNat 64 a)) =
    BitVec.ofNat 64 (bits - a) := by
  rw [w32_of bits hb, w32_of a (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow]; omega

theorem shl2 (len : Nat) (h : len < 2 ^ 60) :
    BitVec.ofNat 64 len <<< 2 = BitVec.ofNat 64 (4 * len) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]; omega

/-- What the store leaves alone. -/
abbrev K_s (s0 s : State) : Prop :=
  KeepRegs [8#5, 19#5, 21#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s0 s

set_option maxHeartbeats 16000000 in
/-- `0x230a98`: `bits -= a`, store the digit `(total >> bits) & mask` at `ptr[len]`, `len += 1`,
and leave when `len = k`. -/
theorem store (s : State) (ptr w0 : BitVec 64) (w1 : BitVec 32) (a bits len T k : Nat)
    (ha : a < 24) (hab : a ≤ bits) (hb8 : bits < a + 8) (hlen : len < 2 ^ 28) (hk : k < 2 ^ 28)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x230a98#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = ptr)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 len)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 bits)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 k)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (T % 2 ^ 32))
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (2 ^ a - 1))
    (hnext : ∀ s' : State, s'.pc = (if len + 1 = k then 0x230afc#64 else 0x230ab8#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (len + 1) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (bits - a) →
      K_s s s' →
      SepWP Harness.Text.textProg target s'
        (((ptr + BitVec.ofNat 64 (4 * len)) ↦₃₂ BitVec.ofNat 32 ((T >>> (bits - a)) % 2 ^ a)) ∗
          ((s.sp + 640#64) ↦₆₄ BitVec.ofNat 64 (len + 1)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((ptr + BitVec.ofNat 64 (4 * len)) ↦₃₂ w1) ∗
        ((s.sp + 640#64) ↦₆₄ w0) ∗ F) post := by
  have hcode := fpk32_hasCode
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

end Harness.Shake.Fpk32
