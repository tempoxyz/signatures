import Spec.Shake256
import VCVio.Algorithms.Keccak

/-! # VCVio's Keccak is the Rust refinement's Keccak

`shake256_eq`: VCVio's executable SHAKE256 (`UInt64` lanes, padded block absorption, block
squeezing) agrees with `Spec.shake256` (`BitVec 64` lanes, one byte at a time), the SHAKE256 the
Rust extraction is proved against. The steps are one Keccak round (`round_eq`), the
permutation (`f1600_eq`), absorption with padding (`absorb_eq`, `finalize_eq`) and the squeeze
(`squeeze_char`, `squeezeXof_toList`). -/

namespace KeccakEq
open VCVio.Algorithms

abbrev K := Spec.Keccak.State

def bv (s : Array UInt64) : K := s.map UInt64.toBitVec

theorem bv_get (s : Array UInt64) (i : Nat) : (bv s)[i]! = s[i]!.toBitVec := by
  by_cases h : i < s.size
  · simp [bv, getElem!_pos, h]
  · simp [bv, getElem!_neg, h]; rfl

theorem rc_eq : Keccak.roundConstants.map UInt64.toBitVec = Spec.Keccak.rc := by decide +kernel

theorem rho_eq : Keccak.rhoLUT = Spec.Keccak.rotations := by decide

/-- The lane π moves to position `j`: the inverse of VCVio's `piLUT`. -/
def src (j : Nat) : Nat := (j % 5 + 3 * (j / 5)) % 5 + 5 * (j % 5)

theorem rho_lt : ∀ i < 25, Keccak.rhoLUT[i]! < 64 := by decide

theorem rotl64_eq (x : UInt64) (n : Nat) (h : n < 64) :
    (Keccak.rotl64 x n).toBitVec = x.toBitVec.rotateLeft n := by
  rw [BitVec.rotateLeft_def]
  simp only [Keccak.rotl64, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_shiftRight]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [BitVec.ushiftRight_eq_zero]
  · have h1 : (n.toUInt64.toBitVec % 64).toNat = n := by
      simp [BitVec.toNat_umod, Nat.mod_eq_of_lt h]
    have h2 : ((64 - n).toUInt64.toBitVec % 64).toNat = 64 - n := by
      simp [BitVec.toNat_umod]
      omega
    rw [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', h1, h2, Nat.mod_eq_of_lt h]

theorem size_foldl_set (p : Nat → Nat) (g : Nat → UInt64) (l : List Nat) (B : Array UInt64) :
    (l.foldl (fun B' i => B'.set! (p i) (g i)) B).size = B.size := by
  induction l generalizing B with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, ih]; simp

theorem foldl_set_get (p : Nat → Nat) (g : Nat → UInt64) (l : List Nat) (B : Array UInt64)
    (j : Nat) (hj : j < B.size) :
    (l.foldl (fun B' i => B'.set! (p i) (g i)) B)[j]! =
      match l.reverse.find? (fun i => p i == j) with
      | some i => g i
      | none => B[j]! := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    have hs := size_foldl_set p g l B
    rw [List.foldl_append, List.reverse_append]
    simp only [List.foldl_cons, List.foldl_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, List.find?_cons]
    by_cases hx : p x = j
    · subst hx
      rw [show (p x == p x) = true from beq_self_eq_true _]
      exact Array.getElem!_set!_self _ _ _ (by rw [hs]; exact hj)
    · rw [show (p x == j) = false from by simp [hx], ← ih]
      exact Array.getElem!_set!_ne _ _ _ _ hx

theorem find_pi : ∀ j < 25,
    (List.range 25).reverse.find? (fun i => Keccak.piLUT[i]! == j) = some (src j) := by decide

section Round
variable (s : Array UInt64)

def C : Array UInt64 := (List.range 5).toArray.map fun x =>
  s[x]! ^^^ s[x + 5]! ^^^ s[x + 10]! ^^^ s[x + 15]! ^^^ s[x + 20]!
def D : Array UInt64 := (List.range 5).toArray.map fun x =>
  (C s)[(x + 4) % 5]! ^^^ Keccak.rotl64 (C s)[(x + 1) % 5]! 1
def s1 : Array UInt64 := (List.range 25).toArray.map fun i => s[i]! ^^^ (D s)[i % 5]!
def B : Array UInt64 := (List.range 25).foldl
  (fun B' i => B'.set! Keccak.piLUT[i]! (Keccak.rotl64 (s1 s)[i]! Keccak.rhoLUT[i]!))
  (Array.replicate 25 0)
def s2 : Array UInt64 := (List.range 25).toArray.map fun i =>
  let x := i % 5; let y := i / 5
  (B s)[i]! ^^^ (~~~(B s)[(x + 1) % 5 + 5 * y]! &&& (B s)[(x + 2) % 5 + 5 * y]!)

theorem round_def (rc : UInt64) : Keccak.round s rc = (s2 s).set! 0 ((s2 s)[0]! ^^^ rc) := rfl

theorem map_range_get {n : Nat} (f : Nat → UInt64) {i : Nat} (h : i < n) :
    ((List.range n).toArray.map f)[i]! = f i := by
  simp [getElem!_pos, h]

theorem C_get {x : Nat} (h : x < 5) : ((C s)[x]!).toBitVec = Spec.Keccak.parity (bv s) x := by
  rw [C, map_range_get _ h]; simp [Spec.Keccak.parity, bv_get]

theorem D_get {x : Nat} (h : x < 5) : ((D s)[x]!).toBitVec = Spec.Keccak.delta (bv s) x := by
  rw [D, map_range_get _ h, UInt64.toBitVec_xor, rotl64_eq _ 1 (by decide),
    C_get _ (Nat.mod_lt _ (by decide)), C_get _ (Nat.mod_lt _ (by decide))]
  rfl

theorem s1_get {i : Nat} (h : i < 25) : ((s1 s)[i]!).toBitVec = Spec.Keccak.theta (bv s) i := by
  rw [s1, map_range_get _ h, UInt64.toBitVec_xor, D_get _ (Nat.mod_lt _ (by decide)), ← bv_get]
  rfl

theorem B_get {j : Nat} (h : j < 25) : ((B s)[j]!).toBitVec = Spec.Keccak.rhoPi (bv s) j := by
  have hsrc : src j < 25 := by unfold src; omega
  rw [B, foldl_set_get _ _ _ _ _ (by simpa using h), find_pi j h]
  rw [rotl64_eq _ _ (rho_lt _ hsrc), s1_get _ hsrc, rho_eq]
  rfl

theorem ofFn_get (f : Fin 25 → BitVec 64) {k : Nat} (hk : k < 25) :
    (Array.ofFn f)[k]! = f ⟨k, hk⟩ := by
  simp [getElem!_pos, hk]

theorem s2_get {i : Nat} (h : i < 25) : ((s2 s)[i]!).toBitVec =
    Spec.Keccak.chi (Array.ofFn (n := 25) fun k => Spec.Keccak.rhoPi (bv s) k.val) i := by
  rw [s2, map_range_get _ h]
  simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not, Spec.Keccak.chi]
  have e1 : (i % 5 + 1) % 5 + 5 * (i / 5) = i / 5 * 5 + (i + 1) % 5 := by omega
  have e2 : (i % 5 + 2) % 5 + 5 * (i / 5) = i / 5 * 5 + (i + 2) % 5 := by omega
  rw [e1, e2, B_get _ h, B_get _ (by omega), B_get _ (by omega), ofFn_get _ h,
    ofFn_get _ (by omega), ofFn_get _ (by omega)]

theorem spec_round_def (a : K) (c : BitVec 64) : Spec.Keccak.round a c =
    Array.ofFn (n := 25) fun i =>
      let b := Array.ofFn (n := 25) fun k => Spec.Keccak.rhoPi a k.val
      if i.val = 0 then Spec.Keccak.chi b i.val ^^^ c else Spec.Keccak.chi b i.val := rfl

/-- One Keccak round. -/
theorem round_eq (rc : UInt64) :
    bv (Keccak.round s rc) = Spec.Keccak.round (bv s) rc.toBitVec := by
  have hsz : (s2 s).size = 25 := by simp only [s2, Array.size_map, List.size_toArray, List.length_range]
  have hl : (bv (Keccak.round s rc)).size = 25 := by
    rw [bv, Array.size_map, round_def, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hsz]
  rw [spec_round_def]
  apply Array.ext
  · rw [hl, Array.size_ofFn]
  · intro i h1 h2
    have hi : i < 25 := hl ▸ h1
    rw [Array.getElem_ofFn, ← getElem!_pos (bv _) i h1, bv_get, round_def]
    dsimp only
    by_cases h0 : i = 0
    · subst h0
      rw [Array.getElem!_set!_self _ _ _ (by rw [hsz]; decide), UInt64.toBitVec_xor, s2_get _ hi]
      rfl
    · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm h0), s2_get _ hi]
      simp only [h0, ↓reduceIte]

end Round

theorem foldl_round_eq (l : List UInt64) (s : Array UInt64) :
    bv (l.foldl Keccak.round s) = (l.map UInt64.toBitVec).foldl Spec.Keccak.round (bv s) := by
  induction l generalizing s with
  | nil => rfl
  | cons c l ih => simp only [List.foldl_cons, List.map_cons, ih, round_eq]

theorem rc_list : (List.range 24).map (Keccak.roundConstants[·]!) = Keccak.roundConstants.toList := by
  decide +kernel

/-- Keccak-f[1600]. -/
theorem f1600_eq (s : Array UInt64) : bv (Keccak.f1600 s) = Spec.Keccak.permute (bv s) := by
  rw [Keccak.f1600, Spec.Keccak.permute, ← Array.foldl_toList, ← rc_eq, Array.toList_map,
    ← foldl_round_eq, ← rc_list, List.foldl_map]

theorem bv_set (s : Array UInt64) (k : Nat) (v : UInt64) :
    bv (s.set! k v) = (bv s).setIfInBounds k v.toBitVec := by
  simp [bv, Array.map_setIfInBounds]

theorem lane_byte (u : UInt8) (i : Nat) :
    (u.toNat.toUInt64 <<< ((i % 8) * 8).toUInt64).toBitVec = u.toBitVec.zeroExtend 64 <<< (8 * (i % 8)) := by
  have hi : i % 8 * 8 < 64 := by omega
  have h1 : (((i % 8) * 8).toUInt64.toBitVec % 64).toNat = 8 * (i % 8) := by
    simp [BitVec.toNat_umod, Nat.mod_eq_of_lt hi]; omega
  rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', h1]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp

theorem xor_step (s : Array UInt64) (i : Nat) (u : UInt8) :
    bv (s.set! (i / 8) (s[i / 8]! ^^^ (u.toNat.toUInt64 <<< ((i % 8) * 8).toUInt64))) =
      Spec.Keccak.xorByte (bv s) i u.toBitVec := by
  rw [bv_set, UInt64.toBitVec_xor, lane_byte, ← bv_get]
  rfl

def padList (n : Nat) : List UInt8 :=
  if 136 - n % 136 = 1 then [0x1f ||| 0x80]
  else 0x1f :: (List.replicate (136 - n % 136 - 2) 0 ++ [0x80])

def padded (input : ByteArray) : ByteArray := input ++ ByteArray.mk (padList input.size).toArray

def xorBlock (P : ByteArray) (b : Nat) (s : Array UInt64) : Array UInt64 :=
  (List.range 136).foldl (fun s i =>
    s.set! (i / 8) (s[i / 8]! ^^^ (P[b * 136 + i]!.toNat.toUInt64 <<< ((i % 8) * 8).toUInt64))) s

theorem absorb_def (input : ByteArray) : Keccak.absorb input 136 0x1f =
    (List.range ((padded input).size / 136)).foldl (fun s b => Keccak.f1600 (xorBlock (padded input) b s))
      (Array.replicate 25 0) := by
  simp only [Keccak.absorb, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range', pure_bind,
    List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure]
  rfl

section Sponge
open Spec.Keccak

def xorBytes : K → Nat → List Spec.Byte → K
  | a, _, [] => a
  | a, p, b :: l => xorBytes (xorByte a p b) (p + 1) l

theorem xorBytes_append (a : K) (p : Nat) (l₁ l₂ : List Spec.Byte) :
    xorBytes a p (l₁ ++ l₂) = xorBytes (xorBytes a p l₁) (p + l₁.length) l₂ := by
  induction l₁ generalizing a p with
  | nil => rfl
  | cons b l ih => simp only [List.cons_append, xorBytes, ih, List.length_cons]; congr 1; omega

theorem xorByte_zero (a : K) (p : Nat) : xorByte a p 0#8 = a := by
  unfold xorByte
  by_cases h : p / 8 < a.size
  · simp [getElem!_pos, h, Array.setIfInBounds]
  · exact Array.setIfInBounds_eq_of_size_le (by omega)

theorem xorByte_xorByte (a : K) (p : Nat) (x y : Spec.Byte) :
    xorByte (xorByte a p x) p y = xorByte a p (x ^^^ y) := by
  unfold xorByte
  by_cases h : p / 8 < a.size
  · rw [Array.setIfInBounds_setIfInBounds, getElem!_pos _ _ (by simpa using h), Array.getElem_setIfInBounds_self]
    congr 1
    rw [BitVec.xor_assoc]
    congr 1
    ext k hk
    simp only [BitVec.getElem_xor, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth, BitVec.zeroExtend_eq_setWidth]
    by_cases hk' : k < 8 * (p % 8) <;> simp [hk']
  · simp only [Array.setIfInBounds_eq_of_size_le (show a.size ≤ p / 8 by omega)]

theorem xorBytes_zeros (a : K) (p n : Nat) : xorBytes a p (List.replicate n 0#8) = a := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, xorBytes, xorByte_zero, ih]

theorem feed_lt (l : List Spec.Byte) (a : K) (p : Nat) (h : p + l.length < 136) :
    l.foldl feed (a, p) = (xorBytes a p l, p + l.length) := by
  induction l generalizing a p with
  | nil => rfl
  | cons b l ih =>
    simp only [List.length_cons] at h
    have : p + 1 ≠ 136 := by omega
    simp only [List.foldl_cons, feed, this, ↓reduceIte, xorBytes]
    rw [ih _ _ (by omega)]
    simp only [List.length_cons]; congr 1; omega

theorem feed_eq (l : List Spec.Byte) (a : K) (p : Nat) (hp : p < 136) (h : p + l.length = 136) :
    l.foldl feed (a, p) = (permute (xorBytes a p l), 0) := by
  obtain ⟨l, b, rfl⟩ : ∃ l' b, l = l' ++ [b] := by
    cases l using List.reverseRecOn with
    | nil => simp at h; omega
    | append_singleton l b _ => exact ⟨l, b, rfl⟩
  simp only [List.length_append, List.length_singleton] at h
  rw [List.foldl_append, feed_lt l a p (by omega), xorBytes_append]
  simp only [List.foldl_cons, List.foldl_nil, feed, show p + l.length + 1 = 136 by omega, ↓reduceIte,
    xorBytes]

theorem feed_pos (l : List Spec.Byte) (a : K) (p : Nat) (h : p < 136) :
    (l.foldl feed (a, p)).2 = (p + l.length) % 136 := by
  induction l generalizing a p with
  | nil => simp [Nat.mod_eq_of_lt h]
  | cons b l ih =>
    simp only [List.foldl_cons, feed, List.length_cons]
    split
    · rw [ih _ _ (by omega)]; omega
    · rw [ih _ _ (by omega)]; congr 1; omega

theorem xorBlock_range' (P : ByteArray) (base j n : Nat) (s : Array UInt64) :
    bv ((List.range' j n).foldl (fun s i =>
      s.set! (i / 8) (s[i / 8]! ^^^ (P[base + i]!.toNat.toUInt64 <<< ((i % 8) * 8).toUInt64))) s) =
    xorBytes (bv s) j ((List.range' j n).map fun i => P[base + i]!.toBitVec) := by
  induction n generalizing j s with
  | zero => rfl
  | succ n ih =>
    simp only [List.range'_succ, List.foldl_cons, List.map_cons, xorBytes, ih, xor_step]

def blockList (P : ByteArray) (b : Nat) : List Spec.Byte :=
  (List.range 136).map fun i => P[b * 136 + i]!.toBitVec

theorem xorBlock_eq (P : ByteArray) (b : Nat) (s : Array UInt64) :
    bv (xorBlock P b s) = xorBytes (bv s) 0 (blockList P b) := by
  rw [xorBlock, blockList, List.range_eq_range', xorBlock_range']

theorem absorbFold_eq (P : ByteArray) (l : List Nat) (s : Array UInt64) :
    bv (l.foldl (fun s b => Keccak.f1600 (xorBlock P b s)) s) =
      l.foldl (fun a b => permute (xorBytes a 0 (blockList P b))) (bv s) := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih => simp only [List.foldl_cons, ih, f1600_eq, xorBlock_eq]

theorem blocks (nb : Nat) (L : List Spec.Byte) (hL : L.length = 136 * nb) (a : K) :
    L.foldl feed (a, 0) =
      ((List.range nb).foldl (fun a b => permute (xorBytes a 0 ((L.drop (b * 136)).take 136))) a, 0) := by
  induction nb generalizing L with
  | zero => simp_all
  | succ nb ih =>
    have h1 : (L.take (136 * nb)).length = 136 * nb := by simp [hL]
    have h2 : (L.drop (136 * nb)).length = 136 := by simp [hL]; omega
    have hsplit : L = L.take (136 * nb) ++ L.drop (136 * nb) := (List.take_append_drop _ _).symm
    rw [hsplit, List.foldl_append, ih _ h1, feed_eq _ _ 0 (by omega) (by omega), List.range_succ,
      List.foldl_append]
    simp only [List.take_append_drop, List.foldl_cons, List.foldl_nil]
    have hlast : List.take 136 (List.drop (nb * 136) L) = List.drop (136 * nb) L := by
      rw [Nat.mul_comm]; exact List.take_of_length_le (by omega)
    have hfold : List.foldl (fun a b => permute (xorBytes a 0
          (List.take 136 (List.drop (b * 136) (List.take (136 * nb) L))))) a (List.range nb) =
        List.foldl (fun a b => permute (xorBytes a 0 (List.take 136 (List.drop (b * 136) L)))) a
          (List.range nb) := by
      apply List.foldl_ext
      intro x b hb
      rw [List.mem_range] at hb
      rw [List.drop_take, List.take_take]
      congr 4
      omega
    rw [hlast, hfold]

def bytesOf (P : ByteArray) : List Spec.Byte := P.data.toList.map UInt8.toBitVec

theorem bytesOf_length (P : ByteArray) : (bytesOf P).length = P.size := by
  simp only [bytesOf, List.length_map, Array.length_toList]; rfl

theorem blockList_eq (P : ByteArray) (b : Nat) (h : (b + 1) * 136 ≤ P.size) :
    blockList P b = ((bytesOf P).drop (b * 136)).take 136 := by
  apply List.ext_getElem
  · simp [blockList, bytesOf_length]; omega
  · intro i h1 h2
    have hi : i < 136 := by simpa [blockList] using h1
    have hk : b * 136 + i < P.size := by
      have := Nat.add_mul b 1 136
      omega
    have hk' : b * 136 + i < P.data.size := hk
    simp only [blockList, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop,
      bytesOf, Array.getElem_toList, getElem!_pos P (b * 136 + i) hk]
    rfl

theorem padList_length (n : Nat) : (padList n).length = 136 - n % 136 := by
  unfold padList
  split <;> simp <;> omega

theorem padded_size (input : ByteArray) :
    (padded input).size = 136 * ((padded input).size / 136) := by
  have : (padded input).size = input.size + (136 - input.size % 136) := by
    rw [padded, ByteArray.size_append, ← padList_length]
    rfl
  rw [this]
  omega

theorem bytesOf_padded (input : ByteArray) :
    bytesOf (padded input) = bytesOf input ++ (padList input.size).map UInt8.toBitVec := by
  simp [bytesOf, padded, ByteArray.data_append]

theorem bv_zero : bv (Array.replicate 25 0) = initial.1 := by
  simp [bv, initial]

/-- VCVio's padded absorption is the bytewise absorption of the padded input. -/
theorem absorb_eq (input : ByteArray) :
    bv (Keccak.absorb input 136 0x1f) = ((bytesOf (padded input)).foldl feed initial).1 := by
  rw [absorb_def, absorbFold_eq, bv_zero, show initial = (initial.1, 0) from rfl,
    blocks ((padded input).size / 136) _ (by rw [bytesOf_length]; exact padded_size input)]
  dsimp only
  apply List.foldl_ext
  intro x b hb
  rw [List.mem_range] at hb
  have := padded_size input
  rw [blockList_eq _ _ (by rw [Nat.add_mul]; omega)]

theorem pad_xor (a : K) (n : Nat) :
    xorBytes a (n % 136) ((padList n).map UInt8.toBitVec) = xorByte (xorByte a (n % 136) 0x1f) 135 0x80 := by
  unfold padList
  have hlt := Nat.mod_lt n (show 136 > 0 by decide)
  split
  · rename_i h
    have : n % 136 = 135 := by omega
    rw [this]
    simp only [List.map_cons, List.map_nil, xorBytes, xorByte_xorByte]
    rfl
  · rename_i h
    simp only [List.map_cons, List.map_append, List.map_replicate, List.map_nil, xorBytes]
    rw [xorBytes_append]
    simp only [xorBytes, List.length_replicate]
    rw [show UInt8.toBitVec 0 = 0#8 from rfl, xorBytes_zeros, show n % 136 + 1 + (136 - n % 136 - 2) = 135 by omega]
    rfl

/-- Absorbing the padding is `finalize`. -/
theorem finalize_eq (input : ByteArray) :
    ((bytesOf (padded input)).foldl feed initial).1 = finalize ((bytesOf input).foldl feed initial) := by
  rw [bytesOf_padded, List.foldl_append]
  have hp : ((bytesOf input).foldl feed (initial.1, 0)).2 = input.size % 136 := by
    rw [feed_pos _ _ _ (by decide), Nat.zero_add, bytesOf_length]
  change ((padList input.size).map UInt8.toBitVec |>.foldl feed ((bytesOf input).foldl feed (initial.1, 0))).1 =
    finalize ((bytesOf input).foldl feed (initial.1, 0))
  generalize (bytesOf input).foldl feed (initial.1, 0) = st at hp ⊢
  obtain ⟨a, pos⟩ := st
  subst hp
  rw [feed_eq _ _ _ (Nat.mod_lt _ (by decide)) (by simp [padList_length]; omega), pad_xor]
  rfl

theorem squeeze_range' (a : K) (k pos rest : Nat) (h : pos + k ≤ 136) :
    squeeze a pos (k + rest) = (List.range' pos k).map (extractByte a) ++ squeeze a (pos + k) rest := by
  induction k generalizing pos with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + rest = (k + rest) + 1 by omega]
    simp only [squeeze, show pos ≠ 136 by omega, ↓reduceIte, List.range'_succ, List.map_cons,
      List.cons_append]
    rw [ih _ (by omega), show pos + 1 + k = pos + (k + 1) by omega]

theorem squeeze_136 (a : K) (rest : Nat) : squeeze a 136 rest = squeeze (permute a) 0 rest := by
  cases rest with
  | zero => simp only [squeeze]
  | succ m => simp [squeeze]

theorem range_split (q r : Nat) (F G : Nat → Spec.Byte) (hG : ∀ i < r, F (q + i) = G i) :
    (List.range q).map F ++ (List.range r).map G = (List.range (q + r)).map F := by
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact (hG i (List.mem_range.mp hi)).symm

/-- Output byte `k` is byte `k % 136` of the state after `k / 136` further permutations. -/
theorem squeeze_char (n : Nat) (a : K) :
    squeeze a 0 n = (List.range n).map fun k => extractByte (permute^[k / 136] a) (k % 136) := by
  induction n using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    by_cases hn : n < 136
    · have := squeeze_range' a n 0 0 (by omega)
      simp only [Nat.add_zero, Nat.zero_add] at this
      rw [this, squeeze, List.append_nil, ← List.range_eq_range']
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rfl
    · obtain ⟨m, rfl⟩ : ∃ m, n = 136 + m := ⟨n - 136, by omega⟩
      have hfirst : (List.range 136).map (extractByte a) =
          (List.range 136).map fun k => extractByte (permute^[k / 136] a) (k % 136) := by
        apply List.map_congr_left
        intro k hk
        rw [List.mem_range] at hk
        rw [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
        rfl
      rw [squeeze_range' a 136 0 m (by omega), Nat.zero_add, squeeze_136, ih m (by omega),
        ← List.range_eq_range', hfirst]
      refine range_split 136 m _ _ fun i _ => ?_
      rw [show (136 + i) / 136 = i / 136 + 1 by omega, show (136 + i) % 136 = i % 136 by omega,
        Function.iterate_succ_apply]

def vbyte (t : Array UInt64) (i : Nat) : UInt8 :=
  ((t[i / 8]! >>> ((i % 8) * 8).toUInt64) &&& 0xFF).toUInt8

theorem vbyte_eq (t : Array UInt64) (i : Nat) : (vbyte t i).toBitVec = extractByte (bv t) i := by
  have hi : i % 8 * 8 < 64 := by omega
  have h1 : (((i % 8) * 8).toUInt64.toBitVec % 64).toNat = 8 * (i % 8) := by
    simp [BitVec.toNat_umod, Nat.mod_eq_of_lt hi]; omega
  rw [vbyte, extractByte, bv_get, UInt64.toBitVec_toUInt8, UInt64.toBitVec_and, UInt64.toBitVec_shiftRight,
    BitVec.ushiftRight_eq', h1]
  ext k hk
  simp only [BitVec.getElem_setWidth, BitVec.truncate_eq_setWidth]
  have h255 : ∀ k < 8, (UInt64.toBitVec 255).getLsbD k = true := by decide
  rw [BitVec.getLsbD_and, h255 k hk, Bool.and_true]

theorem squeeze_toList (t : Array UInt64) (r : Nat) :
    (Keccak.squeeze t r).data.toList = (List.range r).map (vbyte t) := by
  apply List.ext_getElem
  · simp [Keccak.squeeze]
  · intro i h1 h2
    simp only [Keccak.squeeze, Array.toList_ofFn, List.getElem_ofFn, List.getElem_map, List.getElem_range]
    rfl

theorem iterate_f1600 (j : Nat) (s : Array UInt64) :
    bv (Keccak.f1600^[j] s) = permute^[j] (bv s) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, f1600_eq]

def vout (s : Array UInt64) (k : Nat) : UInt8 := vbyte (Keccak.f1600^[k / 136] s) (k % 136)

theorem fullBlocks_eq (s : Array UInt64) (q : Nat) :
    (Keccak.squeezeFullBlocks s 136 q).1 = Keccak.f1600^[q] s ∧
      (Keccak.squeezeFullBlocks s 136 q).2.data.toList = (List.range (136 * q)).map (vout s) := by
  induction q with
  | zero => exact ⟨rfl, rfl⟩
  | succ q ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by rw [Keccak.squeezeFullBlocks, h1, Function.iterate_succ_apply'], ?_⟩
    rw [Keccak.squeezeFullBlocks, ByteArray.data_append, Array.toList_append, h2, squeeze_toList, h1,
      show 136 * (q + 1) = 136 * q + 136 by omega, List.range_add, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp, vout, show (136 * q + i) / 136 = q by omega,
      show (136 * q + i) % 136 = i by omega]

theorem squeezeXof_toList (s : Array UInt64) (n : Nat) :
    (Keccak.squeezeXof s 136 n).data.toList = (List.range n).map (vout s) := by
  obtain ⟨h1, h2⟩ := fullBlocks_eq s (n / 136)
  rw [Keccak.squeezeXof]
  split
  · exact absurd ‹136 = 0› (by decide)
  rw [ByteArray.data_append, Array.toList_append, h2, squeeze_toList, h1]
  conv_rhs => rw [← Nat.div_add_mod n 136, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have := Nat.mod_lt n (show 136 > 0 by decide)
  simp only [Function.comp, vout, show (136 * (n / 136) + i) / 136 = n / 136 by omega,
    show (136 * (n / 136) + i) % 136 = i by omega]

/-- VCVio's SHAKE256 on a byte array is `Spec.shake256` on its bytes. -/
theorem shake256_eq (input : ByteArray) (n : Nat) :
    (Keccak.shake256 input n).data.toList.map UInt8.toBitVec = Spec.shake256 (bytesOf input) n := by
  rw [Keccak.shake256, squeezeXof_toList, Spec.shake256, squeeze_char, ← finalize_eq, ← absorb_eq,
    List.map_map]
  apply List.map_congr_left
  intro k _
  simp only [Function.comp, vout, vbyte_eq, iterate_f1600]

end Sponge

end KeccakEq
