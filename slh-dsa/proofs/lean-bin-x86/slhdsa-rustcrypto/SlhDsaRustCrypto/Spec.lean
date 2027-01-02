/-
Specification of RustCrypto `slh_dsa::SigningKey::<Shake128s>::ct_eq` (FIPS 205 SLH-DSA-SHAKE-128s).

A `SigningKey<Shake128s>` is 64 bytes:
  SK.seed (16 B) || SK.prf (16 B) || PK.seed (16 B) || PK.root (16 B).
`CtEq::ct_eq` returns `1` (`Choice::TRUE`) iff all 64 bytes are equal, and `0` (`Choice::FALSE`) otherwise.
-/
import Janus.Amd64.Run

namespace SlhDsaRustCrypto.Spec

abbrev W64 := BitVec 64
abbrev Byte := BitVec 8

/-- Serialized byte length of `SigningKey<Shake128s>` (4 × 16 bytes). -/
def skLen : Nat := 64

/-- Number of 64-bit little-endian words in `SigningKey<Shake128s>`. -/
def skWords : Nat := 8

/-- Byte-level equality specification: `1` iff every byte `0..63` matches, else `0`. -/
def skBytesEq (a b : Nat → Byte) : W64 :=
  if (List.range skLen).all (fun i => a i == b i) then 1 else 0

/-- Word-level equality specification over the 8 little-endian 64-bit words. -/
def skWordsEq (wa wb : Nat → W64) : Bool :=
  (List.range skWords).all (fun i => wa i == wb i)

/-- The 8 little-endian 64-bit words of a 64-byte key buffer at address `base`. -/
def wordAt (m : Janus.Amd64.Memory) (base i : Nat) : W64 :=
  BitVec.ofNat 64 (m.readLE (base + 8 * i) 8)

theorem readLE_eq_iff_bytes_eq (m : Janus.Amd64.Memory) (a b : Nat) :
    ∀ n, m.readLE a n = m.readLE b n ↔ ∀ j, j < n → m.bytes (a + j) = m.bytes (b + j) := by
  intro n
  induction n generalizing a b with
  | zero =>
    simp [Janus.Arm64.Memory.readLE]
  | succ n ih =>
    constructor
    · intro h j hj
      simp only [Janus.Arm64.Memory.readLE] at h
      have hlo : (m.bytes a).toNat = (m.bytes b).toNat := by
        have h1 := (m.bytes a).isLt
        have h2 := (m.bytes b).isLt
        omega
      have hhi : m.readLE (a + 1) n = m.readLE (b + 1) n := by
        have h1 := (m.bytes a).isLt
        have h2 := (m.bytes b).isLt
        omega
      cases j with
      | zero =>
        simpa using BitVec.eq_of_toNat_eq hlo
      | succ j =>
        have := (ih (a + 1) (b + 1)).mp hhi j (by omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    · intro h
      simp only [Janus.Arm64.Memory.readLE]
      have h0 : m.bytes a = m.bytes b := by simpa using h 0 (by omega)
      have hrest : m.readLE (a + 1) n = m.readLE (b + 1) n :=
        (ih (a + 1) (b + 1)).mpr fun j hj => by
          have := h (j + 1) (by omega)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      rw [h0, hrest]

theorem readLE_lt_2_64 (m : Janus.Amd64.Memory) (a : Nat) :
    ∀ n, m.readLE a n < 2 ^ (8 * n) := by
  intro n
  induction n generalizing a with
  | zero => simp [Janus.Arm64.Memory.readLE]
  | succ n ih =>
    simp only [Janus.Arm64.Memory.readLE]
    have h1 := (m.bytes a).isLt
    have h2 := ih (a + 1)
    have hpow : 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
      rw [show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add]; omega
    omega

theorem wordAt_eq_iff (m : Janus.Amd64.Memory) (A B i : Nat) :
    wordAt m A i = wordAt m B i ↔ ∀ j, j < 8 → m.bytes (A + 8 * i + j) = m.bytes (B + 8 * i + j) := by
  unfold wordAt
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at ht
    have hltA := readLE_lt_2_64 m (A + 8 * i) 8
    have hltB := readLE_lt_2_64 m (B + 8 * i) 8
    rw [Nat.mod_eq_of_lt (by simpa using hltA), Nat.mod_eq_of_lt (by simpa using hltB)] at ht
    exact (readLE_eq_iff_bytes_eq m (A + 8 * i) (B + 8 * i) 8).mp ht
  · intro h
    rw [(readLE_eq_iff_bytes_eq m (A + 8 * i) (B + 8 * i) 8).mpr h]

theorem skWordsEq_iff_skBytesEq (m : Janus.Amd64.Memory) (A B : Nat) :
    (if skWordsEq (wordAt m A) (wordAt m B) then (1 : W64) else 0) =
      skBytesEq (fun i => m.bytes (A + i)) (fun i => m.bytes (B + i)) := by
  unfold skBytesEq skWordsEq skLen skWords
  have hiff :
      ((List.range 8).all (fun i => wordAt m A i == wordAt m B i)) =
      ((List.range 64).all (fun i => m.bytes (A + i) == m.bytes (B + i))) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
    constructor
    · intro h j hj
      have hi : j / 8 < 8 := by omega
      have hr : j % 8 < 8 := by omega
      have hw := (wordAt_eq_iff m A B (j / 8)).mp (h (j / 8) hi) (j % 8) hr
      have hA : A + 8 * (j / 8) + j % 8 = A + j := by omega
      have hB : B + 8 * (j / 8) + j % 8 = B + j := by omega
      rwa [hA, hB] at hw
    · intro h i hi
      exact (wordAt_eq_iff m A B i).mpr fun j hj => by
        have := h (8 * i + j) (by omega)
        simpa [Nat.add_assoc] using this
  rw [hiff]

end SlhDsaRustCrypto.Spec
