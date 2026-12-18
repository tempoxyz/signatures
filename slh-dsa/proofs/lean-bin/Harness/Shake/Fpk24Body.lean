/-
`fors_pk_from_sig::<24>` shared pieces: the `FORS_ROOTS` sponge state, the digit vector's
arena lemmas, and byte-region elimination.
-/
import Harness.Shake.Fpk24Frame
import Harness.Shake.Fpk24B2b
import Harness.Shake.Fpk24Trees
import Harness.Shake.Fpk24Fin
import Harness.Shake.Fpk16Body
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Shake.Start24 Harness.Alloc

namespace Harness.Shake.Fpk24

arm64_proof_prelude

theorem enc_eq16 : enc = Fpk16.enc := rfl

/-- The `FORS_ROOTS` sponge over the `K` roots. -/
abbrev rootsSt (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (ds : List Nat) (a K : Nat) : Sponge.Lanes × Nat :=
  Sponge.absorbL (tStart seed layer tree kp) (rootsFrom seed layer tree typ kp sig ds a 0 K)

/-- An `n`-byte region as some `n` bytes. -/
theorem sepWP_bytes {target : BitVec 64} {s : State} {a : BitVec 64} {R : SepProp}
    {post : State → SepProp → Prop} (n : Nat) (hn : n ≤ 2 ^ 64)
    (h : ∀ bs : List (BitVec 8), bs.length = n →
      SepWP Harness.Text.textProg target s ((a ↦ₛ bs) ∗ R) post) :
    SepWP Harness.Text.textProg target s (memRegion a n ∗ R) post := by
  rw [memRegion_eq_exists_bytes a n hn, sepExists_sepConj_left]
  refine SepWP.exists_elim fun bs => ?_
  rw [sepConj_assoc]
  exact SepWP.pure_elim fun hbs => h bs hbs

theorem heap_fold (off : Nat) (R : SepProp) :
    ((0x1244638#64 ↦₆₄ BitVec.ofNat 64 off) ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 off) (0x1000000 - off) ∗ R) = (HeapAt off ∗ R) := by
  simp only [HeapAt, sepConj_assoc]

/-- The empty digit vector the prologue sets up. -/
theorem vec0 (sp : BitVec 64) (off0 : Nat) (R : SepProp) :
    (((sp + 600#64) ↦₆₄ BitVec.ofNat 64 0) ∗ ((sp + 608#64) ↦₆₄ 4#64) ∗ HeapAt off0 ∗ R) =
      (VecMem sp 4#64 [] 0 off0 0 off0 ∗ R) := by
  simp only [VecMem, enc, List.flatMap_nil, pointsToBytes_nil, List.length_nil, Nat.mul_zero,
    Nat.sub_self, memRegion_zero, emp_sepConj, sepConj_assoc]

/-- The digit vector, its spare capacity and the garbage before it are the heap from `off0` to
`off`. -/
theorem vec_free (ptr : BitVec 64) (ds : List Nat) (K cap off0 g off : Nat) (hl : ds.length = K)
    (hok : VecOk ptr K cap off0 g off) :
    (ptr ↦ₛ enc ds) ∗ memRegion (ptr + BitVec.ofNat 64 (4 * K)) (4 * cap - 4 * K) ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 off0) g ⊢
    memRegion (0x244638#64 + BitVec.ofNat 64 off0) (off - off0) := by
  obtain ⟨hlc, _, _, hoff, ⟨hc, hp, ho, hg⟩ | ⟨hc, hp, ho⟩⟩ := hok
  · subst hp ho hg
    have hK : K = 0 := by omega
    subst hK
    have : ds = [] := List.eq_nil_of_length_eq_zero hl
    subst this hc
    simp only [enc, List.flatMap_nil, pointsToBytes_nil, Nat.mul_zero, Nat.sub_self, memRegion_zero,
      sepConj_emp]
    exact Entails.refl _
  · refine Entails.trans (sepConj_mono_left
      (pointsToBytes_entails_memRegion_of_length (a := ptr) (n := 4 * K) (by simp [hl]))) ?_
    rw [← sepConj_assoc, ← memRegion_split' (b := ptr) (b' := ptr + BitVec.ofNat 64 (4 * K))
      (n := 4 * K) (k := 4 * cap - 4 * K) (N := 4 * cap) (by omega) rfl (by omega), sepConj_comm,
      ← memRegion_split' (b := 0x244638#64 + BitVec.ofNat 64 off0) (b' := ptr) (n := g) (k := 4 * cap)
        (N := off - off0) (by omega) (by rw [hp, heap_add]) (by omega)]
    exact Entails.refl _

/-- The arena after the call, as the contract states it. -/
theorem heap_post (ptr : BitVec 64) (ds : List Nat) (K cap off0 g off : Nat) (hl : ds.length = K)
    (hok : VecOk ptr K cap off0 g off) :
    (ptr ↦ₛ enc ds) ∗ memRegion (ptr + BitVec.ofNat 64 (4 * ds.length)) (4 * cap - 4 * ds.length) ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 off0) g ∗ HeapAt off ⊢
    ∃∗ off' : Nat, ⌜off0 ≤ off' ∧ off' ≤ 0x1000000 ∧ off' ≤ off0 + 24 * K + 48⌝ ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 off0) (off' - off0) ∗ HeapAt off' := by
  have hoff : off0 ≤ off ∧ off ≤ 0x1000000 ∧ off ≤ off0 + 24 * K + 48 := by
    obtain ⟨h1, h2, h12, h3, ⟨_, _, h, _⟩ | ⟨_, _, h⟩⟩ := hok <;> omega
  refine Entails.trans ?_ (Entails.sepExists_intro (P := fun o : Nat => ⌜off0 ≤ o ∧ o ≤ 0x1000000 ∧
    o ≤ off0 + 24 * K + 48⌝ ∗ memRegion (0x244638#64 + BitVec.ofNat 64 off0) (o - off0) ∗ HeapAt o) off)
  refine Entails.trans ?_ (Entails.pure_right hoff (Entails.refl _))
  rw [hl, ← sepConj_assoc _ _ (HeapAt off), ← sepConj_assoc _ _ (HeapAt off)]
  exact sepConj_mono_left (vec_free ptr ds K cap off0 g off hl hok)

end Harness.Shake.Fpk24
