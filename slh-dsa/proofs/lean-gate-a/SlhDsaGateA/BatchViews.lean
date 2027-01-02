import SlhDsaGateA.Params
import Spec.Fips205

/-! Fixed-width lanes of the mathematical batch algorithm. The inputs are the
public key and signature returned by the shared FIPS 205 decoders. This module
contains no wire-format parser, rejection logic, or serialization routine. -/

namespace SlhDsaGateA

abbrev Bytes := Spec.Fips205.Bytes

def HashFamily.toSpec : HashFamily → Spec.Fips205.HashFamily
  | .sha2 => .sha2
  | .shake => .shake

def Params.toSpec (p : Params) : Spec.Fips205.Params :=
  ⟨p.n,p.h,p.d,p.hp,p.a,p.k,p.lgW,p.m,p.family.toSpec⟩

structure ForsMtSig (p : Params) where
  sk : Bytes
  auth : List Bytes

structure ForsSignature (p : Params) where
  trees : List (ForsMtSig p)
  trees_len : trees.length = p.k

structure WotsSig (p : Params) where
  chains : List Bytes
  chains_len : chains.length = p.wotsLen
  chains_elem_len : ∀ x ∈ chains, x.length = p.n

structure XmssSig (p : Params) where
  wots : WotsSig p
  auth : List Bytes

structure HypertreeSig (p : Params) where
  layers : List (XmssSig p)
  layers_len : layers.length = p.d

/-- FIPS 205 Algorithm 17 schedules one secret and `a` authentication blocks per tree. -/
def forsSlots (p : Params) (s : Spec.Fips205.Signature) : ForsSignature p :=
  ⟨List.ofFn fun i : Fin p.k =>
    let start := i.val * (p.a + 1)
    let atBlock := Spec.Fips205.block p.toSpec s.forsSig
    ⟨atBlock start, List.ofFn fun j : Fin p.a => atBlock (start + 1 + j.val)⟩, List.length_ofFn⟩

/-- The WOTS chain inputs in each XMSS layer have a statically known lane width. -/
def wotsSlots (p : Params) (s : Spec.Fips205.Signature) (start : Nat) : WotsSig p :=
  ⟨List.ofFn (fun i : Fin p.wotsLen =>
    let block := Spec.Fips205.block p.toSpec s.htSig (start + i.val)
    List.ofFn (fun j : Fin p.n => block[j.val]!)), List.length_ofFn, by
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact List.length_ofFn⟩

/-- FIPS 205 Algorithms 11 and 13: WOTS lanes followed by the authentication path. -/
def htSlots (p : Params) (s : Spec.Fips205.Signature) : HypertreeSig p :=
  ⟨List.ofFn fun i : Fin p.d =>
    let start := i.val * (p.wotsLen + p.hp)
    ⟨wotsSlots p s start, List.ofFn fun j : Fin p.hp =>
      Spec.Fips205.block p.toSpec s.htSig (start + p.wotsLen + j.val)⟩, List.length_ofFn⟩

/-- The fixed-width presentation used in the word-level proof never reads
past a WOTS block of a signature accepted by the shared decoder. -/
theorem wotsSlots_exact (id : ParamId) (bs : Bytes) (s : Spec.Fips205.Signature)
    (h : Spec.Fips205.decodeSig id.params.toSpec bs = some s)
    (i j : Nat) (hi : i < id.params.d) (hj : j < id.params.wotsLen) :
    (wotsSlots id.params s (i * (id.params.wotsLen + id.params.hp))).chains[j]? =
      some (Spec.Fips205.block id.params.toSpec s.htSig (i * (id.params.wotsLen + id.params.hp) + j)) := by
  let p := id.params
  have hlen : s.htSig.length = p.d * (p.wotsLen + p.hp) * p.n := by
    unfold Spec.Fips205.decodeSig at h
    split at h
    · cases h
    next he =>
      cases h
      dsimp only
      rw [List.length_drop, show bs.length = id.params.toSpec.sigBytes from Classical.byContradiction he]
      unfold p
      cases id <;> decide
  let n := i * (p.wotsLen + p.hp) + j
  have hbound : n + 1 ≤ p.d * (p.wotsLen + p.hp) := by
    have hi' : i+1 ≤ p.d := hi
    have hb := Nat.mul_le_mul_right (p.wotsLen + p.hp) hi'
    rw [Nat.succ_mul] at hb
    change j < p.wotsLen at hj
    unfold n; omega
  let block := Spec.Fips205.block p.toSpec s.htSig n
  have hw : block.length = p.n := by
    have hb := Nat.mul_le_mul_right p.n hbound
    rw [Nat.succ_mul] at hb
    unfold block Spec.Fips205.block
    rw [List.length_take, List.length_drop, hlen]
    change min p.n (_ - n * p.n) = p.n
    exact Nat.min_eq_left (by omega)
  simp only [wotsSlots, List.getElem?_ofFn, hj, ↓reduceDIte, Option.some.injEq]
  change List.ofFn (fun j : Fin p.n => block[j.val]!) = block
  apply List.ext_getElem
  · rw [List.length_ofFn, hw]
  · intro k _ hk
    rw [List.getElem_ofFn]
    exact getElem!_pos block k hk

end SlhDsaGateA
