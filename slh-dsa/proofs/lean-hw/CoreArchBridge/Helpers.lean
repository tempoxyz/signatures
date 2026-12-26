module
public import Aeneas.Std.CoreArch.Raw.Simd
public import Aeneas.Std.CoreArch.Raw.AArch64
public import Aeneas.Std.CoreArch.Raw.X86
public import Aeneas.Std.CoreArch.Raw.Memory
public import Aeneas.Std.CoreArch.Simd
public import Aeneas
public import Arm
public import Platform.TypesExternal
public import Shani.TypesExternal

@[expose] public section

/-! # Canonical Little-Endian Bijections & Pure-Kernel Lane Lemmas

Pure kernel-checked helpers (standard Lean axioms only)
relating the per-module SIMD representations in `lean/` and `lean-hw/` to the
hardware-cosimulated `Aeneas.Std.CoreArch.Raw` `BitVec` representation.
-/

namespace CoreArchBridge

open Aeneas.Std
open Aeneas.Std.CoreArch.Raw

/-! ## Canonical Representations -/

/-- `Arm.V` (4 × `u32`) ↔ little-endian `BitVec 128`. -/
@[inline] def armVToBV (v : Arm.V) : BitVec 128 :=
  ofU32x4 v.e0 v.e1 v.e2 v.e3

/-- `Arm.V2` (2 × `u64`) ↔ little-endian `BitVec 128`. -/
@[inline] def armV2ToBV (v : Arm.V2) : BitVec 128 :=
  ofU64x2 v.e0 v.e1

/-- `slhdsa.Intel.Xmm` (4 × `u32`) ↔ little-endian `BitVec 128`. -/
@[inline] def intelRegToBV (r : slhdsa.Intel.Xmm) : BitVec 128 :=
  ofU32x4 r.w0 r.w1 r.w2 r.w3

/-- `Fin 2 → BitVec 64` ↔ little-endian `BitVec 128`. -/
@[inline] def u64x2ToBV (f : Fin 2 → BitVec 64) : BitVec 128 :=
  ofU64x2 (f 0) (f 1)

/-- `Fin 8 → BitVec 32` ↔ little-endian `BitVec 256`. -/
@[inline] def u32x8ToBV (f : Fin 8 → BitVec 32) : BitVec 256 :=
  packLanes 256 32 8 fun i => f ⟨i % 8, Nat.mod_lt _ (by decide)⟩

/-- `Fin 16 → BitVec 32` ↔ little-endian `BitVec 512`. -/
@[inline] def u32x16ToBV (f : Fin 16 → BitVec 32) : BitVec 512 :=
  packLanes 512 32 16 fun i => f ⟨i % 16, Nat.mod_lt _ (by decide)⟩

/-- `Fin 8 → BitVec 64` ↔ little-endian `BitVec 512`. -/
@[inline] def u64x8ToBV (f : Fin 8 → BitVec 64) : BitVec 512 :=
  packLanes 512 64 8 fun i => f ⟨i % 8, Nat.mod_lt _ (by decide)⟩

/-- `RcAvxRust.Lane` (`BitVec 64 × BitVec 64`) ↔ little-endian `BitVec 128`. -/
@[inline] def rcLaneToBV (x : BitVec 64 × BitVec 64) : BitVec 128 :=
  ofU64x2 x.1 x.2

/-- `RcAvxRust.Wide` (two 128-bit lanes) ↔ little-endian `BitVec 256`. -/
@[inline] def rcWideToBV (x : (BitVec 64 × BitVec 64) × (BitVec 64 × BitVec 64)) : BitVec 256 :=
  rcLaneToBV x.2 ++ rcLaneToBV x.1

/-- `List U8` → `List (BitVec 8)`. -/
@[inline] def u8Bytes (bs : List U8) : List (BitVec 8) :=
  bs.map (·.bv)

/-! ## Pure-Kernel Lane Lemmas -/

theorem bv_eq_of_getLane {n w count : Nat} (h : n = count * w) (hw : 0 < w)
    (a b : BitVec n) (hl : ∀ i : Fin count, getLane a w i.val = getLane b w i.val) :
    a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  have hdiv : bit / w < count := by
    have : bit < count * w := h ▸ hbit
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hmod : bit % w < w := Nat.mod_lt bit hw
  have hlane := congrArg (fun x => x.getLsbD (bit % w)) (hl ⟨bit / w, hdiv⟩)
  simp only [getLane, BitVec.getLsbD_extractLsb', hmod, decide_true, Bool.true_and] at hlane
  have heq : bit / w * w + bit % w = bit := by
    have := Nat.div_add_mod bit w
    rw [Nat.mul_comm] at this; exact this
  rwa [heq] at hlane

theorem getLane_u32x8 (f : Fin 8 → BitVec 32) (i : Fin 8) :
    getLane (u32x8ToBV f) 32 i.val = f i := by
  unfold u32x8ToBV
  rw [getLane_packLanes _ i.val i.isLt (by omega)]
  congr 1; ext; exact Nat.mod_eq_of_lt i.isLt

theorem getLane_u32x16 (f : Fin 16 → BitVec 32) (i : Fin 16) :
    getLane (u32x16ToBV f) 32 i.val = f i := by
  unfold u32x16ToBV
  rw [getLane_packLanes _ i.val i.isLt (by omega)]
  congr 1; ext; exact Nat.mod_eq_of_lt i.isLt

theorem getLane_u64x8 (f : Fin 8 → BitVec 64) (i : Fin 8) :
    getLane (u64x8ToBV f) 64 i.val = f i := by
  unfold u64x8ToBV
  rw [getLane_packLanes _ i.val i.isLt (by omega)]
  congr 1; ext; exact Nat.mod_eq_of_lt i.isLt

theorem getLane_self {w : Nat} (v : BitVec w) : getLane v w 0 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [getLane, hj]

theorem getLane_append_lo {m n w : Nat} (hi : BitVec m) (lo : BitVec n) (i : Nat)
    (h : (i + 1) * w ≤ n) :
    getLane (hi ++ lo) w i = getLane lo w i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hmul : (i + 1) * w = i * w + w := by rw [Nat.add_mul, Nat.one_mul]
  have hlt : i * w + j < n := by omega
  simp [getLane, BitVec.getLsbD_append, hj, hlt]

theorem getLane_append_hi {m n w : Nat} (hi : BitVec m) (lo : BitVec n) (i k : Nat)
    (hn : n = k * w) (hge : k ≤ i) :
    getLane (hi ++ lo) w i = getLane hi w (i - k) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have h1 : ¬ (i * w + j < n) := by
    rw [hn]; have := Nat.mul_le_mul_right w hge; omega
  have h2 : i * w + j - n = (i - k) * w + j := by
    rw [hn, Nat.sub_mul]; have := Nat.mul_le_mul_right w hge; omega
  simp [getLane, BitVec.getLsbD_append, hj, h1, h2]

theorem getLane_ofU32x8 (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) (i : Fin 8) :
    getLane (ofU32x8 w0 w1 w2 w3 w4 w5 w6 w7) 32 i.val =
      [w0, w1, w2, w3, w4, w5, w6, w7][i.val]! := by
  rcases i with ⟨i, hi⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  dsimp only; unfold ofU32x8
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · rw [getLane_append_hi _ _ 1 1 (by decide) (by decide), getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · rw [getLane_append_hi _ _ 2 1 (by decide) (by decide), getLane_append_hi _ _ 1 1 (by decide) (by decide),
        getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · rw [getLane_append_hi _ _ 3 1 (by decide) (by decide), getLane_append_hi _ _ 2 1 (by decide) (by decide),
        getLane_append_hi _ _ 1 1 (by decide) (by decide), getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · rw [getLane_append_hi _ _ 4 1 (by decide) (by decide), getLane_append_hi _ _ 3 1 (by decide) (by decide),
        getLane_append_hi _ _ 2 1 (by decide) (by decide), getLane_append_hi _ _ 1 1 (by decide) (by decide),
        getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · rw [getLane_append_hi _ _ 5 1 (by decide) (by decide), getLane_append_hi _ _ 4 1 (by decide) (by decide),
        getLane_append_hi _ _ 3 1 (by decide) (by decide), getLane_append_hi _ _ 2 1 (by decide) (by decide),
        getLane_append_hi _ _ 1 1 (by decide) (by decide), getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · rw [getLane_append_hi _ _ 6 1 (by decide) (by decide), getLane_append_hi _ _ 5 1 (by decide) (by decide),
        getLane_append_hi _ _ 4 1 (by decide) (by decide), getLane_append_hi _ _ 3 1 (by decide) (by decide),
        getLane_append_hi _ _ 2 1 (by decide) (by decide), getLane_append_hi _ _ 1 1 (by decide) (by decide),
        getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · rw [getLane_append_hi _ _ 7 1 (by decide) (by decide), getLane_append_hi _ _ 6 1 (by decide) (by decide),
        getLane_append_hi _ _ 5 1 (by decide) (by decide), getLane_append_hi _ _ 4 1 (by decide) (by decide),
        getLane_append_hi _ _ 3 1 (by decide) (by decide), getLane_append_hi _ _ 2 1 (by decide) (by decide),
        getLane_append_hi _ _ 1 1 (by decide) (by decide), getLane_self]; rfl

theorem getLane128_append (hi lo : BitVec 128) :
    getLane (hi ++ lo) 128 0 = lo ∧ getLane (hi ++ lo) 128 1 = hi := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [getLane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hj]
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [getLane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    have h1 : ¬ (128 + j < 128) := by omega
    simp [hj, h1]

theorem getLane_packLanes_eq (n w count : Nat) (h : n = count * w) (hw : 0 < w)
    (a : BitVec n) :
    packLanes n w count (fun i => getLane a w i) = a := by
  apply bv_eq_of_getLane h hw
  intro i
  rw [getLane_packLanes _ i.val i.isLt (by
    have hle : i.val + 1 ≤ count := i.isLt
    have := Nat.mul_le_mul_right w hle
    omega)]

theorem getLane_xor {n w : Nat} (a b : BitVec n) (i : Nat) :
    getLane (a ^^^ b) w i = getLane a w i ^^^ getLane b w i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [getLane, hj]

theorem getLane_and {n w : Nat} (a b : BitVec n) (i : Nat) :
    getLane (a &&& b) w i = getLane a w i &&& getLane b w i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [getLane, hj]

theorem getLane_or {n w : Nat} (a b : BitVec n) (i : Nat) :
    getLane (a ||| b) w i = getLane a w i ||| getLane b w i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [getLane, hj]

theorem getLane_not {n w : Nat} (a : BitVec n) (i : Nat) (hbound : (i + 1) * w ≤ n) :
    getLane (~~~a) w i = ~~~(getLane a w i) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hmul : (i + 1) * w = i * w + w := by rw [Nat.add_mul, Nat.one_mul]
  have h1 : i * w + j < n := by omega
  simp [getLane, hj, h1]

theorem getLane_zero {n w : Nat} (i : Nat) :
    getLane (0 : BitVec n) w i = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [getLane, hj]

theorem getLane_zero_ofNat {n w : Nat} (i : Nat) :
    getLane (0#n) w i = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [getLane, hj]

theorem u8Bytes_getElem! (bs : List U8) (i : Nat) :
    (u8Bytes bs)[i]! = (bs[i]!).bv := by
  unfold u8Bytes
  by_cases h : i < bs.length
  · simp [h]
  · simp [h]; rfl

/-! ## `CoreArch.bitcast` Elaboration & Roundtrip Checks

Covers every type family accepted by `aeneas-patches/0018` (`bitcast_byte_width`):
signed/unsigned 8..64-bit scalars, SIMD registers, fixed-size arrays, and nested arrays.
-/

section BitcastChecks

theorem bitcast_i8_u8_roundtrip (x : I8) :
    ((CoreArch.bitcast x : Result U8) >>= (fun y => (CoreArch.bitcast y : Result I8))) =
      Result.ok x := by
  simp [CoreArch.bitcast, CoreArch.bitcast_roundtrip]

theorem bitcast_i16_u16_roundtrip (x : I16) :
    ((CoreArch.bitcast x : Result U16) >>= (fun y => (CoreArch.bitcast y : Result I16))) =
      Result.ok x := by
  simp [CoreArch.bitcast, CoreArch.bitcast_roundtrip]

theorem bitcast_u8x16_m128i_roundtrip (x : Aeneas.Std.Array U8 16#usize) :
    ((CoreArch.bitcast x : Result CoreArch.core.core_arch.x86.__m128i) >>=
      (fun y => (CoreArch.bitcast y : Result (Aeneas.Std.Array U8 16#usize)))) = Result.ok x := by
  simp [CoreArch.bitcast, CoreArch.bitcast_roundtrip]

theorem bitcast_u32x4_uint32x4_roundtrip (x : Aeneas.Std.Array U32 4#usize) :
    ((CoreArch.bitcast x : Result CoreArch.core.core_arch.arm_shared.neon.uint32x4_t) >>=
      (fun y => (CoreArch.bitcast y : Result (Aeneas.Std.Array U32 4#usize)))) = Result.ok x := by
  simp [CoreArch.bitcast, CoreArch.bitcast_roundtrip]

theorem bitcast_u64x8_m512i_roundtrip (x : Aeneas.Std.Array U64 8#usize) :
    ((CoreArch.bitcast x : Result CoreArch.core.core_arch.x86.__m512i) >>=
      (fun y => (CoreArch.bitcast y : Result (Aeneas.Std.Array U64 8#usize)))) = Result.ok x := by
  simp [CoreArch.bitcast, CoreArch.bitcast_roundtrip]

theorem bitcast_nested_u8x4x4_m128i_roundtrip
    (x : Aeneas.Std.Array (Aeneas.Std.Array U8 4#usize) 4#usize) :
    ((CoreArch.bitcast x : Result CoreArch.core.core_arch.x86.__m128i) >>=
      (fun y => (CoreArch.bitcast y :
        Result (Aeneas.Std.Array (Aeneas.Std.Array U8 4#usize) 4#usize)))) = Result.ok x := by
  simp [CoreArch.bitcast, CoreArch.bitcast_roundtrip]

end BitcastChecks

end CoreArchBridge
