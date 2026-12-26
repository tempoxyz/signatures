/-
`slh_verify_with::<Shake, 16>` (`0x2329d0`): the whole function against FIPS 205
Algorithm 24 (`Spec.slhVerify`), on a valid SHAKE parameter set with `n = 16` and `ctx.length < 256`.
-/
import Harness.Shake.Vfy16Main
import Harness.Shake.Vfy16Spec
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start16 Harness.Shake.Xmss16 Harness.Alloc

namespace Harness.Shake.Vfy16

arm64_proof_prelude

theorem frame272 (sp : BitVec 64) : memRegion (sp - 272#64) 272 =
    (memRegion (sp - 272#64) 8 ∗
      memRegion (sp - 272#64 + 8#64) 8 ∗
      memRegion (sp - 272#64 + 16#64) 8 ∗
      memRegion (sp - 272#64 + 24#64) 8 ∗
      memRegion (sp - 272#64 + 32#64) 4 ∗
      memRegion (sp - 272#64 + 36#64) 4 ∗
      memRegion (sp - 272#64 + 40#64) 8 ∗
      memRegion (sp - 272#64 + 48#64) 8 ∗
      memRegion (sp - 272#64 + 56#64) 4 ∗
      memRegion (sp - 272#64 + 60#64) 4 ∗
      memRegion (sp - 272#64 + 64#64) 24 ∗
      memRegion (sp - 272#64 + 88#64) 24 ∗
      memRegion (sp - 272#64 + 112#64) 8 ∗
      memRegion (sp - 272#64 + 120#64) 8 ∗
      memRegion (sp - 272#64 + 128#64) 4 ∗
      memRegion (sp - 272#64 + 132#64) 4 ∗
      memRegion (sp - 272#64 + 136#64) 4 ∗
      memRegion (sp - 272#64 + 140#64) 4 ∗
      memRegion (sp - 272#64 + 144#64) 16 ∗
      memRegion (sp - 272#64 + 160#64) 16 ∗
      memRegion (sp - 272#64 + 176#64) 8 ∗
      memRegion (sp - 272#64 + 184#64) 8 ∗
      memRegion (sp - 272#64 + 192#64) 8 ∗
      memRegion (sp - 272#64 + 200#64) 8 ∗
      memRegion (sp - 272#64 + 208#64) 8 ∗
      memRegion (sp - 272#64 + 216#64) 8 ∗
      memRegion (sp - 272#64 + 224#64) 8 ∗
      memRegion (sp - 272#64 + 232#64) 8 ∗
      memRegion (sp - 272#64 + 240#64) 8 ∗
      memRegion (sp - 272#64 + 248#64) 8 ∗
      memRegion (sp - 272#64 + 256#64) 8 ∗
      memRegion (sp - 272#64 + 264#64) 8) := by
  rw [memRegion_split (sp - 272#64) 8 264 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 8#64) 8 256 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 16#64) 8 248 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 24#64) 8 240 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 32#64) 4 236 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 36#64) 4 232 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 40#64) 8 224 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 48#64) 8 216 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 56#64) 4 212 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 60#64) 4 208 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 64#64) 24 184 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 88#64) 24 160 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 112#64) 8 152 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 120#64) 8 144 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 128#64) 4 140 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 132#64) 4 136 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 136#64) 4 132 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 140#64) 4 128 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 144#64) 16 112 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 160#64) 16 96 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 176#64) 8 88 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 184#64) 8 80 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 192#64) 8 72 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 200#64) 8 64 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 208#64) 8 56 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 216#64) 8 48 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 224#64) 8 40 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 232#64) 8 32 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 240#64) 8 24 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 248#64) 8 16 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 256#64) 8 8 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem frame272post (sp : BitVec 64) : memRegion (sp - 272#64) 272 =
    (memRegion (sp - 272#64) 4 ∗
      memRegion (sp - 272#64 + 4#64) 4 ∗
      memRegion (sp - 272#64 + 8#64) 8 ∗
      memRegion (sp - 272#64 + 16#64) 8 ∗
      memRegion (sp - 272#64 + 24#64) 8 ∗
      memRegion (sp - 272#64 + 32#64) 4 ∗
      memRegion (sp - 272#64 + 36#64) 4 ∗
      memRegion (sp - 272#64 + 40#64) 8 ∗
      memRegion (sp - 272#64 + 48#64) 8 ∗
      memRegion (sp - 272#64 + 56#64) 4 ∗
      memRegion (sp - 272#64 + 60#64) 4 ∗
      memRegion (sp - 272#64 + 64#64) 8 ∗
      memRegion (sp - 272#64 + 72#64) 8 ∗
      memRegion (sp - 272#64 + 80#64) 8 ∗
      memRegion (sp - 272#64 + 88#64) 8 ∗
      memRegion (sp - 272#64 + 96#64) 8 ∗
      memRegion (sp - 272#64 + 104#64) 8 ∗
      memRegion (sp - 272#64 + 112#64) 8 ∗
      memRegion (sp - 272#64 + 120#64) 8 ∗
      memRegion (sp - 272#64 + 128#64) 4 ∗
      memRegion (sp - 272#64 + 132#64) 4 ∗
      memRegion (sp - 272#64 + 136#64) 4 ∗
      memRegion (sp - 272#64 + 140#64) 4 ∗
      memRegion (sp - 272#64 + 144#64) 16 ∗
      memRegion (sp - 272#64 + 160#64) 16 ∗
      memRegion (sp - 272#64 + 176#64) 8 ∗
      memRegion (sp - 272#64 + 184#64) 8 ∗
      memRegion (sp - 272#64 + 192#64) 8 ∗
      memRegion (sp - 272#64 + 200#64) 8 ∗
      memRegion (sp - 272#64 + 208#64) 8 ∗
      memRegion (sp - 272#64 + 216#64) 8 ∗
      memRegion (sp - 272#64 + 224#64) 8 ∗
      memRegion (sp - 272#64 + 232#64) 8 ∗
      memRegion (sp - 272#64 + 240#64) 8 ∗
      memRegion (sp - 272#64 + 248#64) 8 ∗
      memRegion (sp - 272#64 + 256#64) 8 ∗
      memRegion (sp - 272#64 + 264#64) 8) := by
  rw [memRegion_split (sp - 272#64) 4 268 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 4#64) 4 264 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 8#64) 8 256 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 16#64) 8 248 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 24#64) 8 240 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 32#64) 4 236 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 36#64) 4 232 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 40#64) 8 224 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 48#64) 8 216 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 56#64) 4 212 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 60#64) 4 208 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 64#64) 8 200 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 72#64) 8 192 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 80#64) 8 184 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 88#64) 8 176 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 96#64) 8 168 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 104#64) 8 160 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 112#64) 8 152 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 120#64) 8 144 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 128#64) 4 140 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 132#64) 4 136 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 136#64) 4 132 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 140#64) 4 128 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 144#64) 16 112 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 160#64) 16 96 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 176#64) 8 88 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 184#64) 8 80 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 192#64) 8 72 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 200#64) 8 64 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 208#64) 8 56 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 216#64) 8 48 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 224#64) 8 40 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 232#64) 8 32 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 240#64) 8 24 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 248#64) 8 16 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 256#64) 8 8 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]

/-- The arena from `off0` on, after any number of allocations. -/
abbrev HeapEx (off0 : Nat) : SepProp :=
  ∃∗ off : Nat, ⌜off0 ≤ off ∧ off ≤ 0x1000000⌝ ∗
    memRegion (0x244638#64 + BitVec.ofNat 64 off0) (off - off0) ∗ HeapAt off

theorem heap0 (off0 : Nat) (h : off0 ≤ 0x1000000) : HeapAt off0 ⊢ HeapEx off0 := by
  refine Entails.trans ?_ (Entails.sepExists_intro (P := fun o : Nat => ⌜off0 ≤ o ∧ o ≤ 0x1000000⌝ ∗
    memRegion (0x244638#64 + BitVec.ofNat 64 off0) (o - off0) ∗ HeapAt o) off0)
  refine Entails.pure_right ⟨Nat.le_refl _, h⟩ ?_
  rw [Nat.sub_self, memRegion_zero]
  exact Entails.of_eq (by rw [emp_sepConj])

theorem heap_ent_wc (off0 pOff wcl offF m off' : Nat) (wc dg : List (BitVec 8))
    (hwl : wc.length = wcl) (hdl : dg.length = m)
    (h1 : off0 ≤ pOff) (h2 : pOff + wcl ≤ offF) (h3 : offF + m ≤ off') (h4 : off' ≤ 0x1000000) :
    (memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
     ((0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ wc) ∗
     memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + wcl)) (offF - (pOff + wcl)) ∗
     ((0x244638#64 + BitVec.ofNat 64 offF) ↦ₛ dg) ∗
     memRegion (0x244638#64 + BitVec.ofNat 64 (offF + m)) (off' - (offF + m)) ∗ HeapAt off') ⊢
    HeapEx off0 := by
  refine Entails.trans ?_ (Entails.sepExists_intro (P := fun o : Nat => ⌜off0 ≤ o ∧ o ≤ 0x1000000⌝ ∗
    memRegion (0x244638#64 + BitVec.ofNat 64 off0) (o - off0) ∗ HeapAt o) off')
  refine Entails.pure_right ⟨by omega, h4⟩ ?_
  have hwcR : ((0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ wc) ⊢
      memRegion (0x244638#64 + BitVec.ofNat 64 pOff) wcl :=
    pointsToBytes_entails_memRegion_of_length hwl
  have hdgR : ((0x244638#64 + BitVec.ofNat 64 offF) ↦ₛ dg) ⊢
      memRegion (0x244638#64 + BitVec.ofNat 64 offF) m :=
    pointsToBytes_entails_memRegion_of_length hdl
  have hstep :
      (memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
       ((0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ wc) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + wcl)) (offF - (pOff + wcl)) ∗
       ((0x244638#64 + BitVec.ofNat 64 offF) ↦ₛ dg) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 (offF + m)) (off' - (offF + m)) ∗ HeapAt off') ⊢
      (memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 pOff) wcl ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + wcl)) (offF - (pOff + wcl)) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 offF) m ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 (offF + m)) (off' - (offF + m)) ∗ HeapAt off') :=
    sepConj_mono_right (sepConj_mono hwcR
      (sepConj_mono_right (sepConj_mono hdgR (Entails.refl _))))
  refine Entails.trans hstep (Entails.of_eq ?_)
  have hm1 := Ht16.heap_acc offF (offF + m) off' (by omega) h3 h4
  rw [Nat.add_sub_cancel_left] at hm1
  have hm2 := Ht16.heap_acc pOff (pOff + wcl) offF (by omega) h2 (by omega)
  rw [Nat.add_sub_cancel_left] at hm2
  have hm3 := Ht16.heap_acc off0 pOff offF h1 (by omega) (by omega)
  have hm4 := Ht16.heap_acc off0 offF off' (by omega) (by omega) h4
  simp only [← sepConj_assoc]
  rw [← hm4, ← hm3, ← hm2, ← hm1]
  simp only [sepConj_assoc]

theorem wcBytes_eq_spec (msg ctx : List (BitVec 8)) :
    wcBytes msg ctx = _root_.Spec.withContext msg ctx := by
  simp only [wcBytes, _root_.Spec.withContext, _root_.Spec.toByte, List.cons_append, List.nil_append]
  rfl

theorem pk_split (pk : List (BitVec 8)) (hpk : pk.length = 32)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8)
    (hc : (pk.drop 16).take 16 = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]) :
    (0x1244642#64 ↦ₛ pk) =
    ((0x1244642#64 ↦ₛ pk.take 16) ∗
     (0x1244652#64 ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15])) := by
  rw [pointsToBytes_partition 0x1244642#64 pk 16 (by omega), ← hc,
    List.take_of_length_le (l := pk.drop 16) (by simp [hpk]),
    show (0x1244642#64 + BitVec.ofNat 64 16) = 0x1244652#64 from by decide]

theorem sig_split (sig : List (BitVec 8)) (fs : Nat) (h : 16 + fs ≤ sig.length) :
    (0x1244662#64 ↦ₛ sig) =
    ((0x1244662#64 ↦ₛ sig.take 16) ∗
     (0x1244672#64 ↦ₛ (sig.drop 16).take fs) ∗
     ((0x1244672#64 + BitVec.ofNat 64 fs) ↦ₛ sig.drop (16 + fs))) := by
  rw [pointsToBytes_partition 0x1244662#64 sig 16 (by omega),
    show (0x1244662#64 + BitVec.ofNat 64 16) = 0x1244672#64 from by decide,
    pointsToBytes_partition 0x1244672#64 (sig.drop 16) fs (by simp; omega), List.drop_drop]
  try rw [Nat.add_comm fs 16]

/-- `slh_verify_with::<Shake, 16>`: `x0` the parameter structure, `x1, x2` the message, `x3` the
signature's length, `x4, x5` the context; the public key at `0x1244642`, the signature at
`0x1244662`. Returns `1` exactly when FIPS 205's `slh_verify` accepts. -/
def vfy16Spec : Arm64.Spec (_root_.Spec.Params × BitVec 64 × BitVec 64 × BitVec 64 ×
    List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Nat) where
  pre := fun (p, P, msgp, ctxp, msg, ctx, sig, pk, off0) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = P ∧ s0.readReg64 (.gpr 1#5) = msgp ∧
      s0.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length ∧
      s0.readReg64 (.gpr 3#5) = BitVec.ofNat 64 sig.length ∧
      s0.readReg64 (.gpr 4#5) = ctxp ∧
      s0.readReg64 (.gpr 5#5) = BitVec.ofNat 64 ctx.length ∧
      p.family = .shake ∧ p.n = 16 ∧ p.Valid ∧ pk.length = 32 ∧
      ctx.length < 256 ∧ msg.length < 2 ^ 24 ∧ sig.length < 2 ^ 64 ∧
      off0 + wcBudget ctx.length msg.length + p.m + 24 * p.k + 48 + 1200 * p.d ≤ 0x1000000⌝ ∗
    Prm P 16 p.m p.h p.d p.hp p.a p.k ∗ (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx) ∗
    (0x1244642#64 ↦ₛ pk) ∗ (0x1244662#64 ↦ₛ sig) ∗
    Tables ∗ Thash16.Tables2 ∗ TreeTyp ∗ ForsTyp ∗ rc ∗ HeapAt off0 ∗
    stackFrameAt s0.sp 2240
  post := fun (p, P, msgp, ctxp, msg, ctx, sig, pk, off0) s0 sf =>
    ⌜sf.readReg64 (.gpr 0#5) = if _root_.Spec.slhVerify p msg sig ctx pk then 1#64 else 0#64⌝ ∗
    Prm P 16 p.m p.h p.d p.hp p.a p.k ∗ (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx) ∗
    (0x1244642#64 ↦ₛ pk) ∗ (0x1244662#64 ↦ₛ sig) ∗
    Tables ∗ Thash16.Tables2 ∗ TreeTyp ∗ ForsTyp ∗ rc ∗ HeapEx off0 ∗
    stackFrameAt s0.sp 2240

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
/-- Given `with_context`, `h_msg::<16>`, `fors_pk_from_sig::<16>` and `xmss_pk_from_sig::<16>`. -/
theorem vfy16_ok
    (hwc : subroutine_ok Harness.Text.textProg 0x232464#64 withContextSpec)
    (hhm : subroutine_ok Harness.Text.textProg 0x22b2dc#64 HMsg16.hMsg16Spec)
    (hf : subroutine_ok Harness.Text.textProg 0x22b864#64 Fpk16.fpk16Spec)
    (hx : subroutine_ok Harness.Text.textProg 0x22c650#64 Xpk16.xpk16Spec) :
    subroutine_ok Harness.Text.textProg 0x2329d0#64 vfy16Spec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨p, P, msgp, ctxp, msg, ctx, sig, pk, off0⟩ R s0 hpc hrun hpre hal
  simp only [vfy16Spec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hfam, hn, hv, hpk, hctx, hmsg, hsl, hheap⟩, hm⟩ := hpre
  have hl := hv.lgw_eq
  have hd2 := hv.d_ge
  have hd22 := hv.d_le
  have hp1 := hv.hp_pos
  have hp9 := hv.hp_le
  have ha1 := hv.a_pos
  have ha14 := hv.a_le
  have hk1 := hv.k_pos
  have hk35 := hv.k_le
  have htr := hv.tree_le
  have hhe := hv.h_eq
  have hka : p.k * (p.a + 1) ≤ 35 * 15 := Nat.mul_le_mul hk35 (by omega)
  have hak : p.a * p.k ≤ 14 * 35 := Nat.mul_le_mul ha14 hk35
  have hdX : p.d * ((p.hp + 35) * 16) ≤ 22 * ((9 + 35) * 16) := Nat.mul_le_mul hd22 (by omega)
  have hhB : p.h ≤ 22 * 9 := by rw [hhe]; exact Nat.mul_le_mul hd22 hp9
  have hh2 : 2 * p.hp ≤ p.h := by rw [hhe]; exact Nat.mul_le_mul_right _ hd2
  have hKa : p.k * 2 ^ p.a ≤ 2 ^ 32 := by
    have h2 : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) ha14
    calc p.k * 2 ^ p.a ≤ 35 * 2 ^ 14 := Nat.mul_le_mul hk35 h2
      _ ≤ 2 ^ 32 := by decide
  have hmd : p.mdBytes = (p.a * p.k + 7) / 8 := by
    unfold Spec.Params.mdBytes; rw [Nat.mul_comm]
  have htb : p.treeBytes = (p.h - p.hp + 7) / 8 := by
    unfold Spec.Params.treeBytes; rw [hdiv p hv]
  have hlb : p.leafBytes = (p.hp + 7) / 8 := by
    unfold Spec.Params.leafBytes; rw [hdiv p hv]
  have hmeq : p.m = (p.a * p.k + 7) / 8 + (p.h - p.hp + 7) / 8 + (p.hp + 7) / 8 := by
    rw [hv.m_eq, hmd, htb, hlb]
  have hfsB : p.forsSigBytes = 16 * (p.k * (p.a + 1)) := by
    unfold Spec.Params.forsSigBytes; rw [hn, Nat.add_comm 1 p.a, Nat.mul_comm (p.k * (p.a + 1)) 16]
  have hsB := sig_eq p hn hl hv
  have hfr : stackFrameAt s0.sp 2240 =
      (stackFrameAt s0.sp 272 ∗ stackFrameAt (s0.sp - BitVec.ofNat 64 272) 1968) :=
    stackFrameAt_split s0.sp 272 1968
  rw [hfr, stackFrameAt_eq_memRegion s0.sp 272, frame272] at hm
  simp only [memRegion_eight, memRegion_four] at hm
  simp (config := { maxSteps := 4000000 }) only [sepExists_sepConj_left, sepExists_sepConj_right,
    satisfies_sepExists] at hm
  obtain ⟨w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0, y7, y6, y5, y4, x6, x5, y3, y2, x4, x3,
    y1, y0, x2, x1, x1b, x0, hm⟩ := hm
  refine ⟨_, hm, ?_⟩
  refine sepWP_of_pre_eq ?_ (vchk s0 P 16 p.m p.h p.d p.hp p.a p.k sig.length
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 rfl (by omega) (by omega) (by omega) (by omega) hsl
    (by omega)
    ((msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx) ∗ (0x1244642#64 ↦ₛ pk) ∗ (0x1244662#64 ↦ₛ sig) ∗
      Tables ∗ Thash16.Tables2 ∗ TreeTyp ∗ ForsTyp ∗ rc ∗ HeapAt off0 ∗
      ((s0.sp - 272#64) ↦₆₄ x0) ∗ ((s0.sp - 272#64 + 8#64) ↦₆₄ x1b) ∗
      ((s0.sp - 272#64 + 16#64) ↦₆₄ x1) ∗ ((s0.sp - 272#64 + 24#64) ↦₆₄ x2) ∗
      ((s0.sp - 272#64 + 32#64) ↦₃₂ y0) ∗ ((s0.sp - 272#64 + 36#64) ↦₃₂ y1) ∗
      ((s0.sp - 272#64 + 40#64) ↦₆₄ x3) ∗ ((s0.sp - 272#64 + 48#64) ↦₆₄ x4) ∗
      ((s0.sp - 272#64 + 56#64) ↦₃₂ y2) ∗ ((s0.sp - 272#64 + 60#64) ↦₃₂ y3) ∗
      memRegion (s0.sp - 272#64 + 64#64) 24 ∗ memRegion (s0.sp - 272#64 + 88#64) 24 ∗
      ((s0.sp - 272#64 + 112#64) ↦₆₄ x5) ∗ ((s0.sp - 272#64 + 120#64) ↦₆₄ x6) ∗
      ((s0.sp - 272#64 + 128#64) ↦₃₂ y4) ∗ ((s0.sp - 272#64 + 132#64) ↦₃₂ y5) ∗
      ((s0.sp - 272#64 + 136#64) ↦₃₂ y6) ∗ ((s0.sp - 272#64 + 140#64) ↦₃₂ y7) ∗
      memRegion (s0.sp - 272#64 + 144#64) 16 ∗ memRegion (s0.sp - 272#64 + 160#64) 16 ∗
      stackFrameAt (s0.sp - 272#64) 1968)
    _ _ hpc hrun hal hx0 hx3 ?_)
  · rw [show s0.sp - 272#64 + 176#64 = s0.sp - 96#64 from by bv_omega,
      show s0.sp - 272#64 + 184#64 = s0.sp - 88#64 from by bv_omega,
      show s0.sp - 272#64 + 192#64 = s0.sp - 80#64 from by bv_omega,
      show s0.sp - 272#64 + 200#64 = s0.sp - 72#64 from by bv_omega,
      show s0.sp - 272#64 + 208#64 = s0.sp - 64#64 from by bv_omega,
      show s0.sp - 272#64 + 216#64 = s0.sp - 56#64 from by bv_omega,
      show s0.sp - 272#64 + 224#64 = s0.sp - 48#64 from by bv_omega,
      show s0.sp - 272#64 + 232#64 = s0.sp - 40#64 from by bv_omega,
      show s0.sp - 272#64 + 240#64 = s0.sp - 32#64 from by bv_omega,
      show s0.sp - 272#64 + 248#64 = s0.sp - 24#64 from by bv_omega,
      show s0.sp - 272#64 + 256#64 = s0.sp - 16#64 from by bv_omega,
      show s0.sp - 272#64 + 264#64 = s0.sp - 8#64 from by bv_omega]
    ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 g19 g20 g21 g22 g23 g25 g26 g28 g0 g1 g2 g3 g4 g5 gv
  have hs0 : s0.sp = s1.sp + 272#64 := by rw [hsp1]; bv_omega
  rw [show Saved s0.sp = Saved (s1.sp + 272#64) from by rw [hs0]]
  by_cases hlen : sig.length = 16 + 16 * (p.k * (p.a + 1)) + p.d * ((p.hp + 35) * 16)
  · -- the length matches
    rw [if_pos hlen] at hpc1
    have len16 : ∀ l : List (BitVec 8), l.length = 16 →
        ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15,
          l = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] := by
      intro l hl
      match l, hl with
      | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ =>
        exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, rfl⟩
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, hc⟩ :=
      len16 ((pk.drop 16).take 16) (by simp [hpk])
    have hX' : p.d * (560 + 16 * p.hp) = p.d * ((p.hp + 35) * 16) := by congr 1; omega
    rw [← hsp1, pk_split pk hpk c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 hc,
      sig_split sig (16 * (p.k * (p.a + 1))) (by omega)]
    refine sepWP_of_pre_eq ?_ (vmain hwc hhm hf hx s1 P msgp ctxp x1 x2 x5 x6 x0 x3 x4
      y4 y5 y6 y0 y1 y2 y3
      (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5))
      (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5))
      (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5))
      (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5))
      msg ctx (sig.take 16) (pk.take 16) ((sig.drop 16).take (16 * (p.k * (p.a + 1))))
      (sig.drop (16 + 16 * (p.k * (p.a + 1)))) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
      p.m p.h p.hp p.a p.k (p.k * (p.a + 1)) sig.length p.d off0
      (by simp; omega) (by simp; omega) hctx hmsg (by simp; omega) rfl (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hsl hKa (by omega) (by omega) (by omega) (by omega)
      (by simp; omega) (by omega)
      ((P ↦₆₄ 16#64) ∗ ((P + 20#64) ↦₃₂ BitVec.ofNat 32 p.d) ∗
       ((P + 24#64) ↦₃₂ BitVec.ofNat 32 p.hp) ∗ ((P + 28#64) ↦₃₂ BitVec.ofNat 32 p.a) ∗
       ((P + 32#64) ↦₃₂ BitVec.ofNat 32 p.k) ∗
       ((s1.sp + 8#64) ↦₆₄ x1b) ∗ ((s1.sp + 140#64) ↦₃₂ y7))
      _ hpc1 hrun1 hal1 g0 (by rw [g1, hx1]) (by rw [g2, hx2]) g3 (by rw [g4, hx4]) (by rw [g5, hx5])
      g19 (by rw [g20]; congr 1; omega) g21 g22 g23 g25 g26 (by rw [g28, hX']) ?_)
    · simp only [Prm, sepConj_assoc]; ac_rfl
    intro s' hpc' hrun' hsp' h0 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 hv' capF pOff offF off'
      hp1 hp2 hp4 o1 o2
    refine ⟨fun hmf => ?_, by rw [hsp', hsp1]; bv_omega,
      e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, hv'.trans gv⟩
    have hres : s'.readReg64 (.gpr 0#5) =
        if _root_.Spec.slhVerify p msg sig ctx pk then 1#64 else 0#64 := by
      have hctxF : ¬ ctx.length > 255 := by omega
      simp only [_root_.Spec.slhVerify, hctxF, ↓reduceIte]
      rw [h0, vfy16_eq_spec p hfam hn hl hv (_root_.Spec.withContext msg ctx) sig pk (hlen.trans hsB.symm),
        hc, ← wcBytes_eq_spec msg ctx]
      have hnode : foldF (pk.take 16) ((sig.drop 16).take (16 * (p.k * (p.a + 1))))
          (sig.drop (16 + 16 * (p.k * (p.a + 1))))
          (digF (sig.take 16) (pk.take 16)
            [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
            (wcBytes msg ctx) p.m) p.h p.hp p.a p.k p.d =
          nodeB p (wcBytes msg ctx) sig pk := by
        simp only [foldF, nodeF, digF, nodeB, forsOut, dig, treeB, leafB, treeI, leafI, hmd, htb, hlb,
          hfsB, hc]
      rw [hnode]
      by_cases hq : nodeB p (wcBytes msg ctx) sig pk =
          [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
      · simp [hq]
      · simp [hq]
    have hfl := fold_len (pk.take 16) (sig.drop (16 + 16 * (p.k * (p.a + 1)))) p.hp
      (560 + 16 * p.hp) (List.range' 0 p.d)
      (nodeF (pk.take 16) ((sig.drop 16).take (16 * (p.k * (p.a + 1))))
        (digF (sig.take 16) (pk.take 16)
          [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
          (wcBytes msg ctx) p.m) p.h p.hp p.a p.k,
       treeI ((p.a * p.k + 7) / 8) ((p.h - p.hp + 7) / 8) (p.h - p.hp)
        (digF (sig.take 16) (pk.take 16)
          [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
          (wcBytes msg ctx) p.m),
       leafI ((p.a * p.k + 7) / 8) ((p.h - p.hp + 7) / 8) ((p.hp + 7) / 8) p.hp
        (digF (sig.take 16) (pk.take 16)
          [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
          (wcBytes msg ctx) p.m))
      (Xpk16.finishRef_length _ _ _)
    have hX := heap_ent_wc off0 pOff (2 + ctx.length + msg.length) offF p.m off'
      (wcBytes msg ctx)
      (digF (sig.take 16) (pk.take 16)
        [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
        (wcBytes msg ctx) p.m)
      (wcBytes_length msg ctx) (Xpk16.finishRef_length _ _ _) hp1 hp2 o1 (by omega)
    have hY := pointsToBytes_entails_memRegion_of_length (a := s1.sp + 144#64) hfl
    have hS1968 : (stackFrameAt s1.sp 1936 ∗ stackFrameAt (s1.sp - BitVec.ofNat 64 1936) 32) =
        stackFrameAt s1.sp 1968 := (stackFrameAt_split s1.sp 1936 32).symm
    simp only [Ht16.Used] at hmf
    have h2 := Satisfies.mono (sepConj_mono_left (Entails.trans (Entails.of_eq (by sep_focus))
      (sepConj_mono_left (sepConj_mono hX hY)))) hmf
    clear hmf
    simp only [Ht16.Inv, Halves, At, saved272, BitVec.add_assoc, BitVec.reduceAdd] at h2
    simp only [vfy16Spec, Prm]
    rw [pk_split pk hpk c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 hc,
      sig_split sig (16 * (p.k * (p.a + 1))) (by omega), hfr,
      stackFrameAt_eq_memRegion s0.sp 272, frame272post, ← hsp1, ← hS1968]
    sep_entail
  · -- the length does not match: return `0`
    rw [if_neg hlen] at hpc1
    refine vzero s1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpc1 hrun1 hal1 ?_
    intro s' hpc' hrun' hsp' h0 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 hv'
    refine ⟨fun hmf => ?_, by rw [hsp', hsp1]; bv_omega,
      e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, hv'.trans gv⟩
    have hres : s'.readReg64 (.gpr 0#5) =
        if _root_.Spec.slhVerify p msg sig ctx pk then 1#64 else 0#64 := by
      have hctxF : ¬ ctx.length > 255 := by omega
      have hf' : _root_.Spec.slhVerifyInternal p (_root_.Spec.withContext msg ctx) sig pk = false := by
        unfold _root_.Spec.slhVerifyInternal
        rw [if_pos (by rw [hsB]; exact hlen)]
      simp only [_root_.Spec.slhVerify, hctxF, ↓reduceIte, hf']
      rw [h0]; rfl
    have hX := heap0 off0 (by omega)
    have h2 := Satisfies.mono (sepConj_mono_left (Entails.trans (Entails.of_eq (by sep_focus))
      (sepConj_mono_left hX))) hmf
    clear hmf
    simp only [saved272] at h2
    rw [hsp1] at h2
    simp only [vfy16Spec, Prm]
    rw [hfr, stackFrameAt_eq_memRegion s0.sp 272, frame272]
    sep_entail

/-- Table 2's `SLH-DSA-SHAKE-128s` is a valid parameter set. -/
theorem shake_128s_valid : _root_.Spec.shake_128s.Valid := by
  constructor <;> decide

/-- Table 2's `SLH-DSA-SHAKE-128f` is a valid parameter set. -/
theorem shake_128f_valid : _root_.Spec.shake_128f.Valid := by
  constructor <;> decide

#print axioms vfy16_ok
#print axioms shake_128s_valid
#print axioms shake_128f_valid

end Harness.Shake.Vfy16
