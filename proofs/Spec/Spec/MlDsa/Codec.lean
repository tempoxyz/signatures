import Spec.Fips204

/-!
# Canonical encode/decode round trips for the FIPS 204 wire formats

Public key, secret key and signature encoders of `Spec.Fips204` are inverted by the
corresponding strict decoders on every canonical input, for all three parameter sets.
-/

namespace Spec.MlDsa.Codec

open Spec.Fips204 Spec.Ntt

/-! ## Little-endian integers -/

theorem natToBytesLE_length (v nb : Nat) : (natToBytesLE v nb).length = nb := by
  induction nb generalizing v with
  | zero => rfl
  | succ n ih => simp [natToBytesLE, ih]

theorem bytesToNatLE_natToBytesLE (v nb : Nat) :
    bytesToNatLE (natToBytesLE v nb) = v % 256 ^ nb := by
  induction nb generalizing v with
  | zero => simp [natToBytesLE, bytesToNatLE, Nat.mod_one]
  | succ n ih =>
    have h : (UInt8.ofNat (v % 256)).toNat = v % 256 := by
      simp
    rw [natToBytesLE, bytesToNatLE, ih, h, Nat.pow_succ, Nat.mul_comm (256 ^ n) 256,
      Nat.mod_mul]

theorem natToBytesLE_getElem! (v nb i : Nat) (hi : i < nb) :
    ((natToBytesLE v nb)[i]!).toNat = v / 256 ^ i % 256 := by
  induction nb generalizing v i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [natToBytesLE]
    | succ j =>
      have := ih (v / 256) j (by omega)
      rw [natToBytesLE, List.getElem!_cons_succ, this, Nat.pow_succ, Nat.mul_comm (256 ^ j) 256,
        Nat.div_div_eq_div_mul]

/-! ## Packed fields -/

theorem packNat_lt (w : Nat) (cs : List Nat) : packNat w cs < 2 ^ (w * cs.length) := by
  induction cs with
  | nil => simp [packNat]
  | cons c cs ih =>
    have hc : c % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
    have h1 : 2 ^ w * (packNat w cs + 1) ≤ 2 ^ w * 2 ^ (w * cs.length) :=
      Nat.mul_le_mul_left _ ih
    rw [packNat, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm (w * _) w, Nat.pow_add]
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega

theorem packNat_div (w : Nat) (cs : List Nat) (i : Nat) :
    packNat w cs / 2 ^ (w * i) = packNat w (cs.drop i) := by
  induction i generalizing cs with
  | zero => simp
  | succ i ih =>
    cases cs with
    | nil => simp [packNat]
    | cons c cs =>
      have hp := Nat.two_pow_pos w
      have hc : c % 2 ^ w / 2 ^ w = 0 := Nat.div_eq_of_lt (Nat.mod_lt _ hp)
      rw [List.drop_succ_cons, ← ih cs, Nat.mul_add, Nat.mul_one, Nat.add_comm (w * i) w,
        Nat.pow_add, ← Nat.div_div_eq_div_mul, packNat, Nat.add_mul_div_left _ _ hp, hc,
        Nat.zero_add]

theorem packNat_mod (w : Nat) (cs : List Nat) : packNat w cs % 2 ^ w = cs[0]! % 2 ^ w := by
  cases cs with
  | nil => simp [packNat]
  | cons c cs => simp [packNat]

/-- Field `i` of a packed integer. -/
theorem packNat_field (w : Nat) (cs : List Nat) (i : Nat) :
    packNat w cs / 2 ^ (w * i) % 2 ^ w = cs[i]! % 2 ^ w := by
  rw [packNat_div, packNat_mod]
  simp [List.getElem!_eq_getElem?_getD]

theorem packPoly_length (w : Nat) (cs : List Nat) : (packPoly w cs).length = 32 * w :=
  natToBytesLE_length _ _

theorem map_getElem!_range {α : Type} [Inhabited α] (l : List α) (n : Nat) (h : l.length = n) :
    (List.range n).map (fun i => l[i]!) = l := by
  subst h
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range, getElem!_pos l i h2]

theorem getElem!_mem' {α : Type} [Inhabited α] (l : List α) (i : Nat) (h : i < l.length) :
    l[i]! ∈ l := by
  rw [getElem!_pos l i h]; exact List.getElem_mem h

theorem unpackPoly_packPoly (w : Nat) (cs : List Nat) (hlen : cs.length = 256)
    (hc : ∀ c ∈ cs, c < 2 ^ w) : unpackPoly w (packPoly w cs) = cs := by
  have hv : bytesToNatLE (packPoly w cs) = packNat w cs := by
    rw [packPoly, bytesToNatLE_natToBytesLE]
    apply Nat.mod_eq_of_lt
    have := packNat_lt w cs
    have e : (256 : Nat) ^ (32 * w) = 2 ^ (w * cs.length) := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, hlen]
      congr 1; omega
    rw [e]; exact this
  unfold unpackPoly
  simp only [hv]
  refine Eq.trans ?_ (map_getElem!_range cs 256 hlen)
  apply List.map_congr_left
  intro i hi
  rw [packNat_field]
  exact Nat.mod_eq_of_lt (hc _ (getElem!_mem' cs i (by have := List.mem_range.1 hi; omega)))

/-! ## Reading blocks at an offset -/

theorem getElem!_block (pre blk suf : List UInt8) (off i : Nat) (ho : pre.length = off)
    (hi : i < blk.length) :
    (pre ++ blk ++ suf).toArray[off + i]! = blk[i]! := by
  subst ho
  rw [getElem!_pos _ _ (by simp; omega), getElem!_pos blk i hi]
  simp [hi]

/-- Byte `i` of a packed polynomial embedded at `off`. -/
theorem packed_byte (w : Nat) (cs : List Nat) (pre suf : List UInt8) (off i : Nat)
    (ho : pre.length = off) (hi : i < 32 * w) :
    ((pre ++ packPoly w cs ++ suf).toArray[off + i]!).toNat = packNat w cs / 256 ^ i % 256 := by
  rw [getElem!_block pre _ suf off i ho (by rw [packPoly_length]; exact hi), packPoly,
    natToBytesLE_getElem! _ _ _ hi]

/-- Byte `b` of the group whose bit offset `8 * a` equals `w * n`. -/
theorem packed_group_byte (w : Nat) (cs : List Nat) (pre suf : List UInt8) (off a b n : Nat)
    (ho : pre.length = off) (hi : a + b < 32 * w) (ha : 8 * a = w * n) :
    ((pre ++ packPoly w cs ++ suf).toArray[off + a + b]!).toNat
      = packNat w (cs.drop n) / 256 ^ b % 256 := by
  rw [Nat.add_assoc, packed_byte w cs pre suf off (a + b) ho hi, Nat.pow_add,
    ← Nat.div_div_eq_div_mul]
  have : (256 : Nat) ^ a = 2 ^ (w * n) := by
    rw [← ha, Nat.pow_mul]
  rw [this, packNat_div]

theorem drop_field (w : Nat) (cs : List Nat) (n i : Nat) (hc : ∀ c ∈ cs, c < 2 ^ w)
    (h : n + i < cs.length) :
    packNat w (cs.drop n) / 2 ^ (w * i) % 2 ^ w = cs[n + i]! := by
  rw [packNat_field, ← Nat.mod_eq_of_lt (hc _ (getElem!_mem' cs (n + i) h))]
  simp [List.getElem!_eq_getElem?_getD]

theorem foldl_range_congr {β : Type} (n : Nat) (f g : β → Nat → β) (init : β)
    (h : ∀ acc i, i < n → f acc i = g acc i) :
    (List.range n).foldl f init = (List.range n).foldl g init := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append,
      ih (fun acc i hi => h acc i (by omega))]
    simp [h _ n (by omega)]

theorem foldl_push4 {α : Type} (F : Nat → α) (n : Nat) :
    (List.range n).foldl (fun acc g =>
      (((acc.push (F (4 * g))).push (F (4 * g + 1))).push (F (4 * g + 2))).push (F (4 * g + 3)))
      (#[] : Array α) = ((List.range (4 * n)).map F).toArray := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by omega]
    simp [List.range_succ]

theorem foldl_push2 {α : Type} (F : Nat → α) (n : Nat) :
    (List.range n).foldl (fun acc g => (acc.push (F (2 * g))).push (F (2 * g + 1)))
      (#[] : Array α) = ((List.range (2 * n)).map F).toArray := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    simp [List.range_succ]

/-! ## Fixed-size block concatenation -/

theorem flatMap_range_length {f : Nat → List UInt8} (L n : Nat) (h : ∀ i, i < n → (f i).length = L) :
    ((List.range n).flatMap f).length = L * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (fun i hi => h i (by omega))]
    simp [h n (by omega), Nat.mul_add]

theorem flatMap_range_split {α : Type} (f : Nat → List α) (n i : Nat) (h : i < n) :
    ∃ suf, (List.range n).flatMap f = (List.range i).flatMap f ++ f i ++ suf := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases hin : i = n
    · subst hin; exact ⟨[], by simp⟩
    · obtain ⟨s, hs⟩ := ih (by omega)
      exact ⟨s ++ [n].flatMap f, by rw [hs]; simp⟩

theorem ofFn_eq {α : Type} [Inhabited α] {n : Nat} (f : Fin n → α) (v : Array α)
    (hv : v.size = n) (h : ∀ i (hi : i < n), f ⟨i, hi⟩ = v[i]!) : Array.ofFn f = v := by
  apply Array.ext
  · simp [hv]
  · intro i h1 h2
    rw [Array.getElem_ofFn, h i (by omega), getElem!_pos v i h2]

/-! ## Public key -/

theorem simpleBitUnpack10_packPoly (cs : List Nat) (pre suf : List UInt8) (off : Nat)
    (ho : pre.length = off) (hlen : cs.length = 256) (hc : ∀ c ∈ cs, c < 1024) :
    simpleBitUnpack10 (pre ++ packPoly 10 cs ++ suf).toArray off = cs.toArray := by
  unfold simpleBitUnpack10
  refine Eq.trans (foldl_range_congr 64 _ (fun acc g =>
      (((acc.push (cs[4 * g]!)).push (cs[4 * g + 1]!)).push (cs[4 * g + 2]!)).push
        (cs[4 * g + 3]!)) #[] ?_) ?_
  · intro acc g hg
    have b0 := packed_group_byte 10 cs pre suf off (5 * g) 0 (4 * g) ho (by omega) (by omega)
    have b1 := packed_group_byte 10 cs pre suf off (5 * g) 1 (4 * g) ho (by omega) (by omega)
    have b2 := packed_group_byte 10 cs pre suf off (5 * g) 2 (4 * g) ho (by omega) (by omega)
    have b3 := packed_group_byte 10 cs pre suf off (5 * g) 3 (4 * g) ho (by omega) (by omega)
    have b4 := packed_group_byte 10 cs pre suf off (5 * g) 4 (4 * g) ho (by omega) (by omega)
    have c0 := drop_field 10 cs (4 * g) 0 hc (by omega)
    have c1 := drop_field 10 cs (4 * g) 1 hc (by omega)
    have c2 := drop_field 10 cs (4 * g) 2 hc (by omega)
    have c3 := drop_field 10 cs (4 * g) 3 hc (by omega)
    simp only [Nat.add_zero] at b0 c0
    simp only [b0, b1, b2, b3, b4, ← c0, ← c1, ← c2, ← c3]
    generalize packNat 10 (cs.drop (4 * g)) = V
    simp only [Nat.reducePow, Nat.reduceMul]
    congr 1
    · congr 1
      · congr 1
        · congr 1; omega
        · omega
      · omega
    · omega
  · rw [foldl_push4 (fun i => cs[i]!) 64, map_getElem!_range cs (4 * 64) hlen]

theorem encodePk_length (p : Params) (rho : Bytes) (t1 : Array (Array Nat))
    (hrho : rho.length = 32) : (encodePk p rho t1).length = p.pkBytes := by
  rw [encodePk, List.length_append, flatMap_range_length 320 p.k
    (fun i _ => packPoly_length 10 _), hrho, Params.pkBytes]

theorem decodePk_encodePk (p : Params) (rho : Bytes) (t1 : Array (Array Nat))
    (hrho : rho.length = 32) (hk : t1.size = p.k) (hs : ∀ i, i < p.k → t1[i]!.size = 256)
    (hc : ∀ i j, i < p.k → j < 256 → t1[i]![j]! < 1024) :
    decodePk p (encodePk p rho t1) = some { rho := rho, t1 := t1 } := by
  unfold decodePk
  simp only [encodePk_length p rho t1 hrho, ne_eq, not_true_eq_false, ite_false]
  have h1 : (encodePk p rho t1).take 32 = rho := by
    rw [encodePk, ← hrho, List.take_left]
  have h2 : (Array.ofFn (n := p.k) fun i =>
      simpleBitUnpack10 (encodePk p rho t1).toArray (32 + 320 * i.val)) = t1 := by
    refine ofFn_eq _ t1 hk (fun i hik => ?_)
    obtain ⟨suf, hsuf⟩ := flatMap_range_split (fun i => packPoly 10 t1[i]!.toList) p.k i hik
    have he : encodePk p rho t1 = (rho ++ (List.range i).flatMap
        (fun i => packPoly 10 t1[i]!.toList)) ++ packPoly 10 t1[i]!.toList ++ suf := by
      rw [encodePk, hsuf, ← List.append_assoc, ← List.append_assoc]
    have hd := simpleBitUnpack10_packPoly t1[i]!.toList (rho ++ (List.range i).flatMap
        (fun i => packPoly 10 t1[i]!.toList)) suf (32 + 320 * i) ?_ ?_ ?_
    · rw [← he, Array.toArray_toList] at hd
      exact hd
    · rw [List.length_append, flatMap_range_length 320 i (fun i _ => packPoly_length 10 _), hrho]
    · simpa using hs i hik
    · intro c hcm
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcm
      have hj' : j < t1[i]!.size := by simpa using hj
      have := hc i j hik (by rw [← hs i hik]; exact hj')
      rw [getElem!_pos _ j hj'] at this
      simpa using this
  simp only [h1, h2]

/-! ## Folds described by a state sequence -/

theorem foldl_range_inv {σ : Type} (n : Nat) (f : σ → Nat → σ) (init : σ) (S : Nat → σ)
    (h0 : init = S 0) (hs : ∀ i, i < n → f (S i) i = S (i + 1)) :
    (List.range n).foldl f init = S n := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih (fun i hi => hs i (by omega))]
    simpa using hs n (by omega)

theorem array_map_range {α : Type} [Inhabited α] (a : Array α) (n : Nat) (h : a.size = n) :
    ((List.range n).map (fun i => a[i]!)).toArray = a := by
  apply Array.ext
  · simp [h]
  · intro i h1 h2
    rw [List.getElem_toArray, List.getElem_map, List.getElem_range, getElem!_pos a i h2]

/-! ## Signature: the `z` polynomials -/

/-- The 18-bit group reader of `bitUnpackZPoly`. -/
def rawZ18 (g1 : Int) (arr : Array UInt8) (offset : Nat) : Array Int :=
  (List.range 64).foldl (fun acc g =>
    let base := offset + 9 * g
    let v :=
      arr[base]!.toNat +
      arr[base + 1]!.toNat * (2 ^ 8) +
      arr[base + 2]!.toNat * (2 ^ 16) +
      arr[base + 3]!.toNat * (2 ^ 24) +
      arr[base + 4]!.toNat * (2 ^ 32) +
      arr[base + 5]!.toNat * (2 ^ 40) +
      arr[base + 6]!.toNat * (2 ^ 48) +
      arr[base + 7]!.toNat * (2 ^ 56) +
      arr[base + 8]!.toNat * (2 ^ 64)
    let w0 : Int := ((v % (2 ^ 18)) : Nat)
    let w1 : Int := (((v / (2 ^ 18)) % (2 ^ 18)) : Nat)
    let w2 : Int := (((v / (2 ^ 36)) % (2 ^ 18)) : Nat)
    let w3 : Int := (((v / (2 ^ 54)) % (2 ^ 18)) : Nat)
    acc.push (g1 - w0) |>.push (g1 - w1) |>.push (g1 - w2) |>.push (g1 - w3)) #[]

/-- The 20-bit group reader of `bitUnpackZPoly`. -/
def rawZ20 (g1 : Int) (arr : Array UInt8) (offset : Nat) : Array Int :=
  (List.range 128).foldl (fun acc g =>
    let base := offset + 5 * g
    let v :=
      arr[base]!.toNat +
      arr[base + 1]!.toNat * (2 ^ 8) +
      arr[base + 2]!.toNat * (2 ^ 16) +
      arr[base + 3]!.toNat * (2 ^ 24) +
      arr[base + 4]!.toNat * (2 ^ 32)
    let w0 : Int := ((v % (2 ^ 20)) : Nat)
    let w1 : Int := (((v / (2 ^ 20)) % (2 ^ 20)) : Nat)
    acc.push (g1 - w0) |>.push (g1 - w1)) #[]

theorem bitUnpackZPoly_eq (p : Params) (arr : Array UInt8) (offset : Nat) :
    bitUnpackZPoly p arr offset =
      (let raw := if p.zBits = 18 then rawZ18 (p.gamma1 : Int) arr offset
        else rawZ20 (p.gamma1 : Int) arr offset
      if raw.size = 256 && raw.all (fun c =>
          decide (-((p.gamma1 - 1 : Nat) : Int) ≤ c ∧ c ≤ (p.gamma1 : Int))) then some raw
      else none) := rfl

theorem rawZ18_packPoly (g1 : Int) (cs : List Nat) (pre suf : List UInt8) (off : Nat)
    (ho : pre.length = off) (hlen : cs.length = 256) (hc : ∀ c ∈ cs, c < 2 ^ 18) :
    rawZ18 g1 (pre ++ packPoly 18 cs ++ suf).toArray off
      = ((List.range 256).map fun i => g1 - ((cs[i]! : Nat) : Int)).toArray := by
  unfold rawZ18
  refine Eq.trans (foldl_range_congr 64 _ (fun acc g =>
      (((acc.push (g1 - ((cs[4 * g]! : Nat) : Int))).push (g1 - ((cs[4 * g + 1]! : Nat) : Int))).push
        (g1 - ((cs[4 * g + 2]! : Nat) : Int))).push (g1 - ((cs[4 * g + 3]! : Nat) : Int))) #[] ?_) ?_
  · intro acc g hg
    have b0 := packed_group_byte 18 cs pre suf off (9 * g) 0 (4 * g) ho (by omega) (by omega)
    have b1 := packed_group_byte 18 cs pre suf off (9 * g) 1 (4 * g) ho (by omega) (by omega)
    have b2 := packed_group_byte 18 cs pre suf off (9 * g) 2 (4 * g) ho (by omega) (by omega)
    have b3 := packed_group_byte 18 cs pre suf off (9 * g) 3 (4 * g) ho (by omega) (by omega)
    have b4 := packed_group_byte 18 cs pre suf off (9 * g) 4 (4 * g) ho (by omega) (by omega)
    have b5 := packed_group_byte 18 cs pre suf off (9 * g) 5 (4 * g) ho (by omega) (by omega)
    have b6 := packed_group_byte 18 cs pre suf off (9 * g) 6 (4 * g) ho (by omega) (by omega)
    have b7 := packed_group_byte 18 cs pre suf off (9 * g) 7 (4 * g) ho (by omega) (by omega)
    have b8 := packed_group_byte 18 cs pre suf off (9 * g) 8 (4 * g) ho (by omega) (by omega)
    have c0 := drop_field 18 cs (4 * g) 0 hc (by omega)
    have c1 := drop_field 18 cs (4 * g) 1 hc (by omega)
    have c2 := drop_field 18 cs (4 * g) 2 hc (by omega)
    have c3 := drop_field 18 cs (4 * g) 3 hc (by omega)
    simp only [Nat.add_zero] at b0 c0
    simp only [b0, b1, b2, b3, b4, b5, b6, b7, b8, ← c0, ← c1, ← c2, ← c3]
    generalize packNat 18 (cs.drop (4 * g)) = V
    simp only [Nat.reducePow, Nat.reduceMul]
    have hv : V / 1 % 256 + V / 256 % 256 * 256 + V / 65536 % 256 * 65536
        + V / 16777216 % 256 * 16777216 + V / 4294967296 % 256 * 4294967296
        + V / 1099511627776 % 256 * 1099511627776
        + V / 281474976710656 % 256 * 281474976710656
        + V / 72057594037927936 % 256 * 72057594037927936
        + V / 18446744073709551616 % 256 * 18446744073709551616
        = V % 4722366482869645213696 := by omega
    rw [hv]
    congr 1
    · congr 1
      · congr 1
        · congr 1; omega
        · omega
      · omega
    · omega
  · exact foldl_push4 (fun i => g1 - ((cs[i]! : Nat) : Int)) 64

theorem rawZ20_packPoly (g1 : Int) (cs : List Nat) (pre suf : List UInt8) (off : Nat)
    (ho : pre.length = off) (hlen : cs.length = 256) (hc : ∀ c ∈ cs, c < 2 ^ 20) :
    rawZ20 g1 (pre ++ packPoly 20 cs ++ suf).toArray off
      = ((List.range 256).map fun i => g1 - ((cs[i]! : Nat) : Int)).toArray := by
  unfold rawZ20
  refine Eq.trans (foldl_range_congr 128 _ (fun acc g =>
      (acc.push (g1 - ((cs[2 * g]! : Nat) : Int))).push (g1 - ((cs[2 * g + 1]! : Nat) : Int))) #[] ?_) ?_
  · intro acc g hg
    have b0 := packed_group_byte 20 cs pre suf off (5 * g) 0 (2 * g) ho (by omega) (by omega)
    have b1 := packed_group_byte 20 cs pre suf off (5 * g) 1 (2 * g) ho (by omega) (by omega)
    have b2 := packed_group_byte 20 cs pre suf off (5 * g) 2 (2 * g) ho (by omega) (by omega)
    have b3 := packed_group_byte 20 cs pre suf off (5 * g) 3 (2 * g) ho (by omega) (by omega)
    have b4 := packed_group_byte 20 cs pre suf off (5 * g) 4 (2 * g) ho (by omega) (by omega)
    have c0 := drop_field 20 cs (2 * g) 0 hc (by omega)
    have c1 := drop_field 20 cs (2 * g) 1 hc (by omega)
    simp only [Nat.add_zero] at b0 c0
    simp only [b0, b1, b2, b3, b4, ← c0, ← c1]
    generalize packNat 20 (cs.drop (2 * g)) = V
    simp only [Nat.reducePow, Nat.reduceMul]
    congr 1
    · congr 1; omega
    · omega
  · exact foldl_push2 (fun i => g1 - ((cs[i]! : Nat) : Int)) 128

theorem list_getElem!_toList {α : Type} [Inhabited α] (a : Array α) (i : Nat)
    (h : i < a.size) : a.toList[i]! = a[i]! := by
  rw [getElem!_pos a i h, getElem!_pos a.toList i (by simpa using h)]
  simp

theorem mem_array_getElem! {α : Type} [Inhabited α] {a : Array α} {c : α} (h : c ∈ a) :
    ∃ i, i < a.size ∧ a[i]! = c := by
  obtain ⟨i, hi, hc⟩ := Array.getElem_of_mem h
  exact ⟨i, hi, by rw [getElem!_pos a i hi, hc]⟩

theorem getElem!_map_toList {α β : Type} [Inhabited α] [Inhabited β] (a : Array α) (f : α → β)
    (i : Nat) (h : i < a.size) : (a.toList.map f)[i]! = f a[i]! := by
  rw [getElem!_pos a i h, getElem!_pos (a.toList.map f) i (by simpa using h)]
  simp

theorem bitPackZPoly_length (p : Params) (z : Array Int) :
    (bitPackZPoly p z).length = p.zPolyBytes := packPoly_length _ _

theorem bitUnpackZPoly_bitPackZPoly (p : Params)
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (z : Array Int) (pre suf : List UInt8)
    (off : Nat) (ho : pre.length = off) (hz : z.size = 256)
    (hr : ∀ i, i < 256 → -((p.gamma1 - 1 : Nat) : Int) ≤ z[i]! ∧ z[i]! ≤ (p.gamma1 : Int)) :
    bitUnpackZPoly p (pre ++ bitPackZPoly p z ++ suf).toArray off = some z := by
  have hb : p.zBits = 18 ∧ p.gamma1 = 2 ^ 17 ∨ p.zBits = 20 ∧ p.gamma1 = 2 ^ 19 := by
    rcases hp with rfl | rfl | rfl
    · left; decide
    · right; decide
    · right; decide
  have hback : ((List.range 256).map fun i => (p.gamma1 : Int) -
      (((z.toList.map fun c => ((p.gamma1 : Int) - c).toNat)[i]! : Nat) : Int)).toArray = z := by
    refine Eq.trans ?_ (array_map_range z 256 hz)
    congr 1
    apply List.map_congr_left
    intro i hi
    have hi := List.mem_range.1 hi
    have := hr i hi
    rw [getElem!_map_toList z _ i (by omega)]
    omega
  have hlen : (z.toList.map fun c => ((p.gamma1 : Int) - c).toNat).length = 256 := by
    simp [hz]
  have hall : (z.all fun c =>
      decide (-((p.gamma1 - 1 : Nat) : Int) ≤ c ∧ c ≤ (p.gamma1 : Int))) = true := by
    rw [Array.all_eq_true']
    intro c hc
    obtain ⟨i, hi, rfl⟩ := mem_array_getElem! hc
    exact decide_eq_true (hr i (by omega))
  have hbound : ∀ c ∈ (z.toList.map fun c => ((p.gamma1 : Int) - c).toNat), c < 2 * p.gamma1 := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    obtain ⟨i, hi, rfl⟩ := mem_array_getElem! (Array.mem_toList_iff.1 hx)
    have := hr i (by omega)
    have : 0 < p.gamma1 := by rcases hb with h | h <;> rw [h.2] <;> decide
    omega
  rw [bitUnpackZPoly_eq]
  have hraw : (if p.zBits = 18 then
        rawZ18 (p.gamma1 : Int) (pre ++ bitPackZPoly p z ++ suf).toArray off
      else rawZ20 (p.gamma1 : Int) (pre ++ bitPackZPoly p z ++ suf).toArray off) = z := by
    unfold bitPackZPoly
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]
      simp only [ite_true]
      rw [rawZ18_packPoly _ _ pre suf off ho hlen
        (fun c hc => by have := hbound c hc; rw [h2] at this; omega)]
      exact hback
    · rw [h1]
      simp only [show ¬ ((20 : Nat) = 18) by decide, ite_false]
      rw [rawZ20_packPoly _ _ pre suf off ho hlen
        (fun c hc => by have := hbound c hc; rw [h2] at this; omega)]
      exact hback
  simp only [hraw]
  rw [hall]
  simp [hz]

/-! ## Signature: the hint vector -/

/-- Increasing list of the `true` positions of hint row `i`. -/
def hintIdx (h : Array (Array Bool)) (i : Nat) : List Nat :=
  (List.range 256).filter fun j => h[i]![j]!

/-- Concatenated positions of the first `n` rows. -/
def hintPos (h : Array (Array Bool)) (n : Nat) : List Nat :=
  (List.range n).flatMap (hintIdx h)

theorem hintPos_succ (h : Array (Array Bool)) (n : Nat) :
    hintPos h (n + 1) = hintPos h n ++ hintIdx h n := by
  simp [hintPos, List.range_succ]

theorem hintPos_mono (h : Array (Array Bool)) {m n : Nat} (hmn : m ≤ n) :
    (hintPos h m).length ≤ (hintPos h n).length := by
  induction n with
  | zero => have : m = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ n ih =>
    by_cases he : m = n + 1
    · subst he; exact Nat.le_refl _
    · have := ih (by omega)
      rw [hintPos_succ, List.length_append]; omega

theorem hintIdx_lt {h : Array (Array Bool)} {i x : Nat} (hx : x ∈ hintIdx h i) : x < 256 :=
  List.mem_range.1 (List.mem_filter.1 hx).1

theorem hintIdx_sorted (h : Array (Array Bool)) (i : Nat) :
    (hintIdx h i).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem hintBitPack_eq (p : Params) (h : Array (Array Bool)) :
    hintBitPack p h = (hintPos h p.k).map UInt8.ofNat
      ++ List.replicate (p.omega - (hintPos h p.k).length) 0
      ++ ((List.range p.k).map fun i => (hintPos h (i + 1)).length).map UInt8.ofNat := rfl

theorem hintWeight_eq (h : Array (Array Bool)) (k : Nat) (hk : h.size = k)
    (hs : ∀ i, i < k → h[i]!.size = 256) : hintWeight h = (hintPos h k).length := by
  have hrow : ∀ i, i < k → (h[i]!.toList.filter id).length = (hintIdx h i).length := by
    intro i hi
    have e := map_getElem!_range h[i]!.toList 256 (by simpa using hs i hi)
    rw [← e, List.filter_map, List.length_map, hintIdx]
    congr 1
    apply List.filter_congr
    intro j hj
    have hj := List.mem_range.1 hj
    simp only [Function.comp, id]
    rw [list_getElem!_toList _ _ (by rw [hs i hi]; exact hj)]
  have hfold : ∀ n, n ≤ k → (List.range n).foldl
      (fun acc i => acc + (h[i]!.toList.filter id).length) 0 = (hintPos h n).length := by
    intro n hn
    refine foldl_range_inv n _ 0 (fun i => (hintPos h i).length) (by simp [hintPos]) ?_
    intro i hi
    show (hintPos h i).length + _ = _
    rw [hintPos_succ, List.length_append, hrow i (by omega)]
  rw [← hfold k (Nat.le_refl k)]
  have e : h.toList = (List.range k).map (fun i => h[i]!) := by
    have := congrArg Array.toList (array_map_range h k hk)
    simpa using this.symm
  rw [hintWeight, ← Array.foldl_toList, e, List.foldl_map]

theorem hintBitPack_length (p : Params) (h : Array (Array Bool))
    (hw : (hintPos h p.k).length ≤ p.omega) : (hintBitPack p h).length = p.omega + p.k := by
  rw [hintBitPack_eq]; simp; omega

/-- Set every listed position. -/
def setAll (l : List Nat) (a : Array Bool) : Array Bool := l.foldl (fun a x => a.set! x true) a

theorem setAll_size (l : List Nat) (a : Array Bool) : (setAll l a).size = a.size := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => exact (ih _).trans (by simp)

theorem setAll_getElem! (l : List Nat) (a : Array Bool) (j : Nat) (hj : j < a.size) :
    (setAll l a)[j]! = (a[j]! || decide (j ∈ l)) := by
  induction l generalizing a with
  | nil => simp [setAll]
  | cons x l ih =>
    have := ih (a.set! x true) (by simpa using hj)
    refine Eq.trans this ?_
    have hs : j < (a.set! x true).size := by simpa using hj
    rw [getElem!_pos _ j hs, getElem!_pos a j hj]
    by_cases hx : x = j
    · subst hx; simp
    · have hx' : ¬ j = x := fun h => hx h.symm
      have hg : (a.set! x true)[j] = a[j] := by
        simp only [Array.set!_eq_setIfInBounds]
        exact Array.getElem_setIfInBounds_ne hj hx
      rw [hg]
      simp [hx']

theorem setAll_hintIdx (h : Array (Array Bool)) (i : Nat) (hs : h[i]!.size = 256) :
    setAll (hintIdx h i) (Array.replicate 256 false) = h[i]! := by
  apply Array.ext
  · rw [setAll_size, hs, Array.size_replicate]
  · intro j h1 h2
    have hj : j < 256 := by omega
    have := setAll_getElem! (hintIdx h i) (Array.replicate 256 false) j (by simpa using hj)
    rw [getElem!_pos _ j h1, getElem!_pos _ j (by simpa using hj)] at this
    rw [this, ← getElem!_pos h[i]! j h2]
    simp [hintIdx, hj]

theorem hint_cut_byte (p : Params) (h : Array (Array Bool))
    (hw : (hintPos h p.k).length ≤ p.omega) (ho : p.omega < 256) (i : Nat) (hi : i < p.k) :
    ((hintBitPack p h).toArray[p.omega + i]!).toNat = (hintPos h (i + 1)).length := by
  have hm := hintPos_mono h (show i + 1 ≤ p.k from hi)
  have hl := hintBitPack_length p h hw
  have e := getElem!_block ((hintPos h p.k).map UInt8.ofNat
      ++ List.replicate (p.omega - (hintPos h p.k).length) 0)
    (((List.range p.k).map fun i => (hintPos h (i + 1)).length).map UInt8.ofNat) [] p.omega i
    (by simp; omega) (by simpa using hi)
  rw [List.append_nil] at e
  rw [hintBitPack_eq, e, getElem!_pos _ i (by simpa using hi)]
  simp only [List.getElem_map, List.getElem_range, UInt8.toNat_ofNat']
  omega

theorem hint_pos_byte (p : Params) (h : Array (Array Bool)) (i o : Nat) (hi : i < p.k)
    (ho : o < (hintIdx h i).length) :
    ((hintBitPack p h).toArray[(hintPos h i).length + o]!).toNat = (hintIdx h i)[o]! := by
  obtain ⟨suf, hsuf⟩ := flatMap_range_split (hintIdx h) p.k i hi
  have hs' : hintPos h p.k = hintPos h i ++ hintIdx h i ++ suf := hsuf
  have hlt := hintIdx_lt (getElem!_mem' (hintIdx h i) o ho)
  have e := getElem!_block ((hintPos h i).map UInt8.ofNat) ((hintIdx h i).map UInt8.ofNat)
    (suf.map UInt8.ofNat ++ (List.replicate (p.omega - (hintPos h p.k).length) 0
      ++ ((List.range p.k).map fun i => (hintPos h (i + 1)).length).map UInt8.ofNat))
    (hintPos h i).length o (by simp) (by simpa using ho)
  have e2 : hintBitPack p h = (hintPos h i).map UInt8.ofNat ++ (hintIdx h i).map UInt8.ofNat ++
    (suf.map UInt8.ofNat ++ (List.replicate (p.omega - (hintPos h p.k).length) 0
      ++ ((List.range p.k).map fun i => (hintPos h (i + 1)).length).map UInt8.ofNat)) := by
    have hm : (hintPos h p.k).map UInt8.ofNat = (hintPos h i).map UInt8.ofNat
        ++ (hintIdx h i).map UInt8.ofNat ++ suf.map UInt8.ofNat := by
      rw [hs', List.map_append, List.map_append]
    rw [hintBitPack_eq, hm]
    simp only [List.append_assoc]
  rw [e2, e, getElem!_pos _ o (by simpa using ho)]
  rw [getElem!_pos _ o ho] at hlt ⊢
  simp only [List.getElem_map, UInt8.toNat_ofNat']
  omega

theorem hint_pad_byte (p : Params) (h : Array (Array Bool)) (o : Nat)
    (ho : o < p.omega - (hintPos h p.k).length) :
    (hintBitPack p h).toArray[(hintPos h p.k).length + o]! = 0 := by
  rw [hintBitPack_eq, getElem!_block _ _ _ (hintPos h p.k).length o (by simp) (by simpa using ho),
    getElem!_pos _ o (by simpa using ho)]
  simp

theorem hintBitUnpack_hintBitPack (p : Params) (ho : p.omega < 256) (h : Array (Array Bool))
    (hk : h.size = p.k) (hs : ∀ i, i < p.k → h[i]!.size = 256) (hw : hintWeight h ≤ p.omega) :
    hintBitUnpack p (hintBitPack p h) = some h := by
  rw [hintWeight_eq h p.k hk hs] at hw
  unfold hintBitUnpack
  simp only [hintBitPack_length p h hw, ne_eq, not_true_eq_false, ite_false]
  rw [foldl_range_inv p.k _ _
    (fun i => some (((List.range i).map fun i => h[i]!).toArray, (hintPos h i).length))
    (by simp [hintPos]) ?_]
  · have hpad : ((List.range (p.omega - (hintPos h p.k).length)).all fun offset =>
        (hintBitPack p h).toArray[(hintPos h p.k).length + offset]! == 0) = true := by
      rw [List.all_eq_true]
      intro o ho
      rw [hint_pad_byte p h o (List.mem_range.1 ho)]
      rfl
    simp only [hpad, ite_true, array_map_range h p.k hk]
  · intro i hi
    have hcut := hint_cut_byte p h hw ho i hi
    have hle := hintPos_mono h (show i + 1 ≤ p.k from hi)
    have hsucc : (hintPos h (i + 1)).length = (hintPos h i).length + (hintIdx h i).length := by
      rw [hintPos_succ, List.length_append]
    have hguard : (decide ((hintPos h (i + 1)).length < (hintPos h i).length) ||
        decide ((hintPos h (i + 1)).length > p.omega)) = false := by
      simp; omega
    simp only [hcut, hguard, Bool.false_eq_true, ite_false]
    rw [foldl_range_inv _ _ _
      (fun m => some (setAll ((hintIdx h i).take m) (Array.replicate 256 false),
        ((hintIdx h i).take m).getLast?)) (by simp [setAll]) ?_]
    · simp only [hsucc, Nat.add_sub_cancel_left, List.take_length, setAll_hintIdx h i (hs i hi)]
      simp [List.range_succ]
    · intro m hm
      have hm' : m < (hintIdx h i).length := by omega
      have hb := hint_pos_byte p h i m hi hm'
      have ht : (hintIdx h i).take (m + 1) = (hintIdx h i).take m ++ [(hintIdx h i)[m]!] := by
        rw [getElem!_pos _ m hm', List.take_append_getElem]
      have hset : setAll ((hintIdx h i).take (m + 1)) (Array.replicate 256 false)
          = (setAll ((hintIdx h i).take m) (Array.replicate 256 false)).set!
              (hintIdx h i)[m]! true := by
        rw [ht, setAll, List.foldl_append]; rfl
      have hlast : ((hintIdx h i).take (m + 1)).getLast? = some (hintIdx h i)[m]! := by
        rw [ht]; simp
      simp only [hb, hset, hlast]
      cases hprev : ((hintIdx h i).take m).getLast? with
      | none => rfl
      | some prev =>
        have hmem := List.mem_of_getLast? hprev
        have hsorted := hintIdx_sorted h i
        have hlt : prev < (hintIdx h i)[m]! := by
          have h2 := hsorted.sublist (List.take_sublist (m + 1) _)
          rw [ht, List.pairwise_append] at h2
          exact h2.2.2 prev hmem _ (by simp)
        simp only [Nat.not_le.2 hlt, ite_false]

/-! ## Signature -/

theorem encodeSig_length (p : Params) (cTilde : Bytes) (z : Array (Array Int))
    (h : Array (Array Bool)) (hct : cTilde.length = p.lambdaBytes) (hk : h.size = p.k)
    (hs : ∀ i, i < p.k → h[i]!.size = 256) (hw : hintWeight h ≤ p.omega) :
    (encodeSig p cTilde z h).length = p.sigBytes := by
  rw [hintWeight_eq h p.k hk hs] at hw
  rw [encodeSig, List.length_append, List.length_append, hintBitPack_length p h hw,
    flatMap_range_length p.zPolyBytes p.l (fun i _ => bitPackZPoly_length p _), hct,
    Params.sigBytes, Nat.mul_comm p.l]
  omega

theorem decodeSig_encodeSig (p : Params) (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87)
    (cTilde : Bytes) (z : Array (Array Int)) (h : Array (Array Bool))
    (hct : cTilde.length = p.lambdaBytes) (hl : z.size = p.l)
    (hzs : ∀ j, j < p.l → z[j]!.size = 256)
    (hzr : ∀ j i, j < p.l → i < 256 →
      -((p.gamma1 - 1 : Nat) : Int) ≤ z[j]![i]! ∧ z[j]![i]! ≤ (p.gamma1 : Int))
    (hk : h.size = p.k) (hhs : ∀ i, i < p.k → h[i]!.size = 256) (hw : hintWeight h ≤ p.omega) :
    decodeSig p (encodeSig p cTilde z h) = some { cTilde := cTilde, z := z, h := h } := by
  have ho : p.omega < 256 := by rcases hp with rfl | rfl | rfl <;> decide
  have hzl : ∀ n, ((List.range n).flatMap fun j => bitPackZPoly p z[j]!).length
      = p.zPolyBytes * n :=
    fun n => flatMap_range_length p.zPolyBytes n (fun i _ => bitPackZPoly_length p _)
  have h1 : (encodeSig p cTilde z h).take p.lambdaBytes = cTilde := by
    rw [encodeSig, ← hct, List.append_assoc, List.take_left]
  have h2 : (encodeSig p cTilde z h).drop (p.lambdaBytes + p.l * p.zPolyBytes)
      = hintBitPack p h := by
    have : p.lambdaBytes + p.l * p.zPolyBytes
        = (cTilde ++ (List.range p.l).flatMap fun j => bitPackZPoly p z[j]!).length := by
      rw [List.length_append, hzl, hct, Nat.mul_comm]
    rw [encodeSig, this, List.drop_left]
  unfold decodeSig
  simp only [encodeSig_length p cTilde z h hct hk hhs hw, ne_eq, not_true_eq_false, ite_false,
    h1, h2, hintBitUnpack_hintBitPack p ho h hk hhs hw]
  rw [foldl_range_inv p.l _ _ (fun i => some ((List.range i).map fun i => z[i]!).toArray)
    (by simp) ?_]
  · simp only [array_map_range z p.l hl]
  · intro j hj
    obtain ⟨suf, hsuf⟩ := flatMap_range_split (fun j => bitPackZPoly p z[j]!) p.l j hj
    have he : encodeSig p cTilde z h = (cTilde ++ (List.range j).flatMap
        (fun j => bitPackZPoly p z[j]!)) ++ bitPackZPoly p z[j]! ++ (suf ++ hintBitPack p h) := by
      rw [encodeSig, hsuf]; simp only [List.append_assoc]
    have hd := bitUnpackZPoly_bitPackZPoly p hp z[j]! (cTilde ++ (List.range j).flatMap
        (fun j => bitPackZPoly p z[j]!)) (suf ++ hintBitPack p h)
        (p.lambdaBytes + j * p.zPolyBytes)
        (by rw [List.length_append, hzl, hct, Nat.mul_comm]) (hzs j hj)
        (fun i hi => hzr j i hj hi)
    rw [← he] at hd
    simp only [hd]
    simp [List.range_succ]

/-! ## Secret key -/

theorem centeredModQ_mod (x : Nat) (hx : x < Spec.Ntt.q) : intToModQ (centeredModQ x) = x := by
  have hq : Spec.Ntt.q = 8380417 := rfl
  have hm : x % 8380417 = x := Nat.mod_eq_of_lt hx
  have hx' : x < 8380417 := hx
  unfold intToModQ centeredModQ
  simp only [hq, hm]
  split <;> omega

theorem slice_block (pre blk suf : Bytes) (off len : Nat) (ho : pre.length = off)
    (hl : blk.length = len) : slice (pre ++ blk ++ suf) off len = blk := by
  subst ho hl
  rw [slice, List.append_assoc, List.drop_left, List.take_left]

/-- Offset-binary packing of canonical residues with centered range `(b - 2^w, b]`. -/
theorem residue_roundtrip (w b : Nat) (s : Poly) (hs : s.size = 256)
    (hq : ∀ j, j < 256 → s[j]! < Spec.Ntt.q)
    (hr : ∀ j, j < 256 → centeredModQ s[j]! ≤ (b : Int) ∧
      (b : Int) - centeredModQ s[j]! < ((2 ^ w : Nat) : Int)) :
    ((unpackPoly w (packPoly w (s.toList.map fun c => ((b : Int) - centeredModQ c).toNat))).map
      fun (c : Nat) => intToModQ ((b : Int) - (c : Int))).toArray = s := by
  rw [unpackPoly_packPoly]
  · rw [List.map_map]
    have : s.toList.map ((fun (c : Nat) => intToModQ ((b : Int) - (c : Int))) ∘
        fun c => ((b : Int) - centeredModQ c).toNat) = s.toList.map id := by
      apply List.map_congr_left
      intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_array_getElem! (Array.mem_toList_iff.1 hx)
      have h1 := (hr j (by omega)).1
      simp only [Function.comp, id]
      rw [show (b : Int) - ((((b : Int) - centeredModQ s[j]!).toNat : Nat) : Int)
        = centeredModQ s[j]! by omega]
      exact centeredModQ_mod _ (hq j (by omega))
    rw [this]; simp
  · simp [hs]
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    obtain ⟨j, hj, rfl⟩ := mem_array_getElem! (Array.mem_toList_iff.1 hx)
    have := hr j (by omega)
    omega

/-- A vector of blocks embedded at `off` is read back slice by slice. -/
theorem vec_roundtrip (n L off : Nat) (v : Array Poly) (enc : Poly → Bytes) (dec : Bytes → Poly)
    (pre suf : Bytes) (ho : pre.length = off) (hv : v.size = n)
    (hL : ∀ i, i < n → (enc v[i]!).length = L) (hd : ∀ i, i < n → dec (enc v[i]!) = v[i]!) :
    (Array.ofFn (n := n) fun i => dec (slice
      (pre ++ ((List.range n).flatMap fun i => enc v[i]!) ++ suf) (off + L * i.val) L)) = v := by
  refine ofFn_eq _ v hv (fun i hi => ?_)
  obtain ⟨s, hs⟩ := flatMap_range_split (fun i => enc v[i]!) n i hi
  have he : pre ++ ((List.range n).flatMap fun i => enc v[i]!) ++ suf
      = (pre ++ (List.range i).flatMap fun i => enc v[i]!) ++ enc v[i]! ++ (s ++ suf) := by
    rw [hs]; simp only [List.append_assoc]
  rw [he, slice_block _ _ _ (off + L * i) L
    (by rw [List.length_append, flatMap_range_length L i (fun j hj => hL j (by omega)), ho])
    (hL i hi), hd i hi]

theorem encodeSk_length (p : Params) (rho key tr : Bytes) (s1 s2 t0 : Array Poly)
    (hrho : rho.length = 32) (hkey : key.length = 32) (htr : tr.length = 64) :
    (encodeSk p rho key tr s1 s2 t0).length = p.skBytes := by
  have e : ∀ (v : Array Poly) n, ((List.range n).flatMap fun i => bitPackEtaPoly p v[i]!).length
      = 32 * p.etaBits * n :=
    fun v n => flatMap_range_length _ n (fun i _ => packPoly_length _ _)
  have e0 : ((List.range p.k).flatMap fun i => bitPackT0Poly t0[i]!).length = 416 * p.k :=
    flatMap_range_length _ _ (fun i _ => packPoly_length _ _)
  have ea : 32 * (p.l + p.k) * p.etaBits = 32 * p.etaBits * p.l + 32 * p.etaBits * p.k := by
    rw [← Nat.mul_add, Nat.mul_right_comm]
  rw [encodeSk]
  simp only [List.length_append, e, e0, hrho, hkey, htr, Params.skBytes, ea]
  omega

theorem decodeSk_encodeSk (p : Params) (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87)
    (rho key tr : Bytes) (s1 s2 t0 : Array Poly)
    (hrho : rho.length = 32) (hkey : key.length = 32) (htr : tr.length = 64)
    (h1 : s1.size = p.l) (h2 : s2.size = p.k) (h0 : t0.size = p.k)
    (hs1 : ∀ i, i < p.l → s1[i]!.size = 256) (hs2 : ∀ i, i < p.k → s2[i]!.size = 256)
    (hs0 : ∀ i, i < p.k → t0[i]!.size = 256)
    (hq1 : ∀ i j, i < p.l → j < 256 → s1[i]![j]! < Spec.Ntt.q)
    (hq2 : ∀ i j, i < p.k → j < 256 → s2[i]![j]! < Spec.Ntt.q)
    (hq0 : ∀ i j, i < p.k → j < 256 → t0[i]![j]! < Spec.Ntt.q)
    (hr1 : ∀ i j, i < p.l → j < 256 → (centeredModQ s1[i]![j]!).natAbs ≤ p.eta)
    (hr2 : ∀ i j, i < p.k → j < 256 → (centeredModQ s2[i]![j]!).natAbs ≤ p.eta)
    (hr0 : ∀ i j, i < p.k → j < 256 →
      (-4096 : Int) < centeredModQ t0[i]![j]! ∧ centeredModQ t0[i]![j]! ≤ (4096 : Int)) :
    decodeSk p (encodeSk p rho key tr s1 s2 t0) = some (rho, key, tr, s1, s2, t0) := by
  have heta : 2 * p.eta < 2 ^ p.etaBits := by rcases hp with rfl | rfl | rfl <;> decide
  have hle : ∀ (v : Array Poly) n, ((List.range n).flatMap fun i => bitPackEtaPoly p v[i]!).length
      = 32 * p.etaBits * n :=
    fun v n => flatMap_range_length _ n (fun i _ => packPoly_length _ _)
  have hrt : ∀ s : Poly, s.size = 256 → (∀ j, j < 256 → s[j]! < Spec.Ntt.q) →
      (∀ j, j < 256 → (centeredModQ s[j]!).natAbs ≤ p.eta) →
      ((unpackPoly p.etaBits (bitPackEtaPoly p s)).map fun (c : Nat) =>
        intToModQ ((p.eta : Int) - (c : Int))).toArray = s := by
    intro s hs hq hr
    refine residue_roundtrip p.etaBits p.eta s hs hq (fun j hj => ?_)
    have := hr j hj
    omega
  have a1 : slice (encodeSk p rho key tr s1 s2 t0) 0 32 = rho := by
    have := slice_block [] rho (key ++ tr ++
      ((List.range p.l).flatMap fun i => bitPackEtaPoly p s1[i]!) ++
      ((List.range p.k).flatMap fun i => bitPackEtaPoly p s2[i]!) ++
      ((List.range p.k).flatMap fun i => bitPackT0Poly t0[i]!)) 0 32 rfl hrho
    simpa only [encodeSk, List.nil_append, List.append_assoc] using this
  have a2 : slice (encodeSk p rho key tr s1 s2 t0) 32 32 = key := by
    have := slice_block rho key (tr ++
      ((List.range p.l).flatMap fun i => bitPackEtaPoly p s1[i]!) ++
      ((List.range p.k).flatMap fun i => bitPackEtaPoly p s2[i]!) ++
      ((List.range p.k).flatMap fun i => bitPackT0Poly t0[i]!)) 32 32 hrho hkey
    simpa only [encodeSk, List.append_assoc] using this
  have a3 : slice (encodeSk p rho key tr s1 s2 t0) 64 64 = tr := by
    have := slice_block (rho ++ key) tr (
      ((List.range p.l).flatMap fun i => bitPackEtaPoly p s1[i]!) ++
      ((List.range p.k).flatMap fun i => bitPackEtaPoly p s2[i]!) ++
      ((List.range p.k).flatMap fun i => bitPackT0Poly t0[i]!)) 64 64
      (by rw [List.length_append, hrho, hkey]) htr
    simpa only [encodeSk, List.append_assoc] using this
  have a4 := vec_roundtrip p.l (32 * p.etaBits) 128 s1 (bitPackEtaPoly p)
    (fun b => ((unpackPoly p.etaBits b).map fun (c : Nat) =>
        intToModQ ((p.eta : Int) - (c : Int))).toArray) (rho ++ key ++ tr)
    (((List.range p.k).flatMap fun i => bitPackEtaPoly p s2[i]!) ++
      ((List.range p.k).flatMap fun i => bitPackT0Poly t0[i]!))
    (by simp only [List.length_append, hrho, hkey, htr]) h1 (fun i _ => packPoly_length _ _)
    (fun i hi => hrt _ (hs1 i hi) (fun j hj => hq1 i j hi hj) (fun j hj => hr1 i j hi hj))
  have a5 := vec_roundtrip p.k (32 * p.etaBits) (128 + 32 * p.etaBits * p.l) s2 (bitPackEtaPoly p)
    (fun b => ((unpackPoly p.etaBits b).map fun (c : Nat) =>
        intToModQ ((p.eta : Int) - (c : Int))).toArray)
    (rho ++ key ++ tr ++ ((List.range p.l).flatMap fun i => bitPackEtaPoly p s1[i]!))
    ((List.range p.k).flatMap fun i => bitPackT0Poly t0[i]!)
    (by simp only [List.length_append, hrho, hkey, htr, hle]) h2 (fun i _ => packPoly_length _ _)
    (fun i hi => hrt _ (hs2 i hi) (fun j hj => hq2 i j hi hj) (fun j hj => hr2 i j hi hj))
  have a6 := vec_roundtrip p.k 416 (128 + 32 * p.etaBits * (p.l + p.k)) t0 bitPackT0Poly
    (fun b => ((unpackPoly 13 b).map fun (c : Nat) =>
        intToModQ ((4096 : Int) - (c : Int))).toArray)
    (rho ++ key ++ tr ++ ((List.range p.l).flatMap fun i => bitPackEtaPoly p s1[i]!) ++
      ((List.range p.k).flatMap fun i => bitPackEtaPoly p s2[i]!)) []
    (by simp only [List.length_append, hrho, hkey, htr, hle, Nat.mul_add]; omega) h0
    (fun i _ => packPoly_length _ _)
    (fun i hi => residue_roundtrip 13 4096 _ (hs0 i hi) (fun j hj => hq0 i j hi hj)
      (fun j hj => by have := hr0 i j hi hj; omega))
  rw [← List.append_assoc] at a4
  rw [List.append_nil] at a6
  unfold decodeSk
  simp only [encodeSk_length p rho key tr s1 s2 t0 hrho hkey htr, ne_eq, not_true_eq_false,
    ite_false, a1, a2, a3]
  simp only [encodeSk, a4, a5, a6]

end Spec.MlDsa.Codec
