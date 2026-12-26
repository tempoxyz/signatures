/-
The hypertree fold the binary computes for `n = 24` (`htStep`) is FIPS 205 Algorithm 13's
(`Spec.htVerify`).
-/
import Harness.Shake.Ht24Loop
import Harness.Shake.Ht16Spec
import Harness.Shake.Xpk24Spec

namespace Harness.Shake.Ht24

/-- Layer by layer, from a 24-byte node, a tree below `2^64` and a leaf below `2^32`, with every
layer below `2^32`. -/
theorem htStep_fold (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 24) (hl : p.lgw = 4)
    (hp : Nat) (hhp : p.hp = hp) (hp32 : hp < 32) (seed sig : List (BitVec 8)) (X : Nat)
    (hX : X = p.xmssSigBytes) :
    ∀ (js : List Nat) (st : List (BitVec 8) × Nat × Nat), (∀ j ∈ js, j < 2 ^ 32) →
      st.1.length = 24 → st.2.1 < 2 ^ 64 → st.2.2 < 2 ^ 32 →
      js.foldl (htStep seed sig hp X) st = js.foldl (Ht16.htLayerV p sig seed) st := by
  intro js
  induction js with
  | nil => intro st _ _ _ _; rfl
  | cons j js ih =>
    rintro ⟨node, tree, leaf⟩ hjs hnode ht hleaf
    dsimp only at hnode ht hleaf
    simp only [List.foldl_cons]
    have hj : j < 2 ^ 32 := hjs j (List.mem_cons_self ..)
    have e : htStep seed sig hp X (node, tree, leaf) j = Ht16.htLayerV p sig seed (node, tree, leaf) j := by
      simp only [htStep, Ht16.htLayerV]
      rw [Xpk24.xpk24_eq_spec p hf hn hl hp hhp hp32 seed _ node hnode (BitVec.ofNat 32 j)
        (BitVec.ofNat 64 tree) (BitVec.ofNat 32 leaf) { Spec.Adrs.zero with layer := j, tree := tree }
        (by simp only [BitVec.toNat_ofNat]; omega) (by simp only [BitVec.toNat_ofNat]; omega)]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hleaf, hX, hhp, ProofLib.ByteSlice.slice]
    rw [e]
    refine ih _ (fun j' hj' => hjs j' (List.mem_cons_of_mem _ hj')) ?_ ?_ ?_
    · rw [← e]; exact Xpk24.rootP_length _ _ _ _ _ _ _
    · simp only [Ht16.htLayerV]; exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) ht
    · simp only [Ht16.htLayerV]
      exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
        (Nat.pow_le_pow_right (by decide) (by omega))

/-- The loop's node after all `d` layers, from layer 0, is the root `Spec.htVerify` compares. -/
theorem ht24_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 24) (hl : p.lgw = 4)
    (hp : Nat) (hhp : p.hp = hp) (hp32 : hp < 32) (hd : p.d < 2 ^ 32)
    (seed sig msg : List (BitVec 8)) (hm : msg.length = 24) (t l : Nat) (ht : t < 2 ^ 64)
    (hl32 : l < 2 ^ 32) (root : List (BitVec 8)) :
    Spec.htVerify p msg sig seed t l root =
      (((List.range' 0 p.d).foldl (htStep seed sig hp p.xmssSigBytes) (msg, t, l)).1 == root) := by
  rw [Ht16.htVerify_fold, ← List.range_eq_range', htStep_fold p hf hn hl hp hhp hp32 seed sig _ rfl
    (List.range p.d) (msg, t, l) (fun j hj => by rw [List.mem_range] at hj; omega) hm ht hl32]

end Harness.Shake.Ht24
