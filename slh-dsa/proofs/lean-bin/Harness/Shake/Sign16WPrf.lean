/-
`slh_sign_internal::<16>`'s WOTS+ secret key of chain `c` in the hypertree loop (`0x22a7cc` to the
digit `cbz` at `0x22a920`): the `WOTS_PRF` address, `start::<16>`, the absorb of `SK.seed`,
`finish`, and the NEON extraction of `PRF(PK.seed, SK.seed, ADRS)` into the chain value at
`sp + 0x190`; chain `c`'s digit goes to `x27`.
-/
import Harness.Shake.Sign16WPro
import Harness.Shake.Sign16WLoop
import Harness.Shake.Sign16WFin
import Harness.Shake.Sign16WNeon
import Harness.Shake.Sig16Math
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Thash16 Harness.Shake.Start16

namespace Harness.Shake.Sign16

arm64_proof_prelude

/-- A 16-byte region holds two words. -/
theorem sepWP_region16 {target : BitVec 64} {s : State} (a : BitVec 64) (P : SepProp)
    {post : State → SepProp → Prop}
    (h : ∀ z0 z1 : BitVec 64,
      SepWP Harness.Text.textProg target s ((a ↦₆₄ z0) ∗ ((a + 8#64) ↦₆₄ z1) ∗ P) post) :
    SepWP Harness.Text.textProg target s (memRegion a 16 ∗ P) post := by
  rw [memRegion_uncons a (by decide) (by decide), sepExists_sepConj_left]
  refine SepWP.exists_elim fun z0 => ?_
  rw [show (16 - 8 : Nat) = 8 from rfl, memRegion_eight, sepConj_assoc, sepExists_sepConj_left,
    sepExists_sepConj_right]
  refine SepWP.exists_elim fun z1 => ?_
  exact h z0 z1

/-- The sponge's lanes and position, finished, as the 208-byte region they occupy. -/
theorem lanes_region (p pos : BitVec 64) (L : Sponge.Lanes) (hL : L.length = 25) :
    ((p ↦₆₄* L) ∗ ((p + 200#64) ↦₆₄ pos)) ⊢ memRegion p 208 := by
  rw [sponge_bytes p L hL pos]
  exact pointsToBytes_entails_memRegion_of_length (by simp [unpackL_length, hL])

/-- Two entailments inside a separated conjunction, up to rearrangement. -/
theorem ent2 {A1 A2 B1 B2 L Rt : SepProp} {R : SepProp} (h1 : A1 ⊢ B1) (h2 : A2 ⊢ B2)
    (hl : L = A1 ∗ A2 ∗ R) (hr : B1 ∗ B2 ∗ R = Rt) : L ⊢ Rt := by
  rw [hl, ← hr]
  exact Entails.trans (sepConj_mono_left h1) (sepConj_mono_right (sepConj_mono_left h2))

/-- What the secret-key computation keeps. -/
abbrev KWF : List (BitVec 5) := [21#5, 22#5, 23#5, 24#5, 25#5, 28#5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
theorem wprf (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 start16Spec)
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (L c leaf : Nat) (hc : c < 2 ^ 32) (tree o0 dp vl w : BitVec 64)
    (o1 o2 o3 o4 o5 dv : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a7cc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = s.sp + 448#64)
    (hx20 : s.readReg64 (.gpr 20#5) = s.sp + 176#64)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 L)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 leaf)
    (hx27 : s.readReg64 (.gpr 27#5) = vl)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 c)
    (hnext : ∀ sf : State, sf.pc = (if dv = 0#32 then 0x22aa6c#64 else 0x22a924#64) →
      sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → sf.readReg64 (.gpr 27#5) = BitVec.setWidth 64 dv →
      sf.readReg64 (.gpr 19#5) = s.sp + 448#64 → sf.readReg64 (.gpr 20#5) = s.sp + 176#64 →
      sf.readReg64 (.gpr 29#5) = tree → KeepRegsV KWF s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 400#64) ↦ₛ
            Xmss16.skC seed sk (BitVec.ofNat 32 L) tree (BitVec.ofNat 32 leaf) c) ∗
         memRegion (s.sp + 448#64) 208 ∗ memRegion (s.sp + 656#64) 208 ∗
         At (s.sp + 416#64) (BitVec.ofNat 32 L) tree 5#32 (BitVec.ofNat 32 leaf)
           (BitVec.ofNat 32 c) 0#32 ∗
         ((s.sp + 152#64) ↦₆₄ tree) ∗
         ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 176#64) ↦ₛ sk) ∗ ((s.sp + 168#64) ↦₆₄ vl) ∗
         TabG s.sp ∗ ((s.sp + 160#64) ↦₆₄ dp) ∗ ((dp + BitVec.ofNat 64 (4 * c)) ↦₃₂ dv) ∗
         Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 400#64) 16 ∗ memRegion (s.sp + 448#64) 208 ∗
       memRegion (s.sp + 656#64) 208 ∗ Xmss16.Cells (s.sp + 416#64) o0 o1 o2 o3 o4 o5 ∗
       ((s.sp + 152#64) ↦₆₄ tree) ∗
       ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 176#64) ↦ₛ sk) ∗ ((s.sp + 168#64) ↦₆₄ w) ∗
       TabG s.sp ∗ ((s.sp + 160#64) ↦₆₄ dp) ∗ ((dp + BitVec.ofNat 64 (4 * c)) ↦₃₂ dv) ∗
       Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  refine sepWP_region16 _ _ fun z0 z1 => ?_
  generalize hA : result seed (BitVec.ofNat 32 L) tree 5#32 (BitVec.ofNat 32 leaf)
    (BitVec.ofNat 32 c) 0#32 = res
  -- the setup and `start`
  refine sepWP_of_pre_eq ?_ (wpro h16 s seed hseed L c leaf hc tree o0 o1 o2 o3 o4 o5
    (((s.sp + 400#64) ↦₆₄ z0) ∗ (((s.sp + 400#64) + 8#64) ↦₆₄ z1) ∗ memRegion (s.sp + 656#64) 208 ∗
      ((s.sp + 176#64) ↦ₛ sk) ∗ ((s.sp + 168#64) ↦₆₄ w) ∗ TabG s.sp ∗
      ((s.sp + 160#64) ↦₆₄ dp) ∗ ((dp + BitVec.ofNat 64 (4 * c)) ↦₃₂ dv) ∗ F)
    target post hpc hrun hal hx23 hx25 hx28 ?_)
  · ac_rfl
  intro sf hpcf hrunf half hspf hx8f hx26f hx29f hkf
  rw [hA] at hx8f ⊢
  rw [← hspf, show (512 : Nat) = 176 + 336 from rfl, stackFrameAt_split sf.sp 176 336]
  have hA0 : res.1.length = 25 := by rw [← hA]; exact result_length _ _ _ _ _ _ _
  have hk0 : res.2 < 136 := by rw [← hA]; exact Sponge.absorbL_pos _ _ (by decide)
  have hx20f : sf.readReg64 (.gpr 20#5) = sf.sp + 176#64 := by
    rw [hkf.1 20#5 (by decide), hx20, hspf]
  have hx19f : sf.readReg64 (.gpr 19#5) = sf.sp + 448#64 := by
    rw [hkf.1 19#5 (by decide), hx19, hspf]
  -- the absorb of `SK.seed`
  refine sepWP_of_pre_eq ?_ (wp_loop sk hsk 15 sf (sf.sp + 448#64) (sf.sp + 176#64) res.1 res.2 0
    (memRegion (sf.sp + 656#64) 208 ∗ ((sf.sp + 168#64) ↦₆₄ w) ∗
      At (sf.sp + 416#64) (BitVec.ofNat 32 L) tree 5#32 (BitVec.ofNat 32 leaf)
        (BitVec.ofNat 32 c) 0#32 ∗
      ((sf.sp + 152#64) ↦₆₄ tree) ∗
      ((sf.sp + 280#64) ↦ₛ seed) ∗ Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗
      ((sf.sp + 400#64) ↦₆₄ z0) ∗ (((sf.sp + 400#64) + 8#64) ↦₆₄ z1) ∗ TabG sf.sp ∗
      ((sf.sp + 160#64) ↦₆₄ dp) ∗ ((dp + BitVec.ofNat 64 (4 * c)) ↦₃₂ dv) ∗ F)
    target post hA0 hk0 rfl rfl hpcf hrunf half (by rw [hx8f]) (by rw [hx26f]) hx20f hx19f ?_)
  · simp only [Inv_wp]; ac_rfl
  intro s2 hpc2 hrun2 hal2 hsp2 hx82 hx202 hx192 hk2
  simp only [List.drop_zero] at hx82
  simp only [List.drop_zero]
  generalize hfin : Sponge.absorbL (res.1, res.2) sk = fs at *
  have hA1 : fs.1.length = 25 := by rw [← hfin]; exact Sponge.absorbL_length _ _ hA0
  have hfp : fs.2 < 136 := by rw [← hfin]; exact Sponge.absorbL_pos _ _ hk0
  have hkk : (BitVec.ofNat 64 fs.2).toNat = fs.2 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hx272 : s2.readReg64 (.gpr 27#5) = vl := by
    rw [hk2.1 27#5 (by decide), hkf.1 27#5 (by decide), hx27]
  -- `finish`
  refine sepWP_of_pre_eq ?_ (wfinP hmc s2 fs.1 hA1 (BitVec.ofNat 64 fs.2) w
    (by rw [hkk]; exact hfp)
    (((sf.sp + 176#64) ↦ₛ sk) ∗
      At (sf.sp + 416#64) (BitVec.ofNat 32 L) tree 5#32 (BitVec.ofNat 32 leaf)
        (BitVec.ofNat 32 c) 0#32 ∗
      ((sf.sp + 152#64) ↦₆₄ tree) ∗
      ((sf.sp + 280#64) ↦ₛ seed) ∗ Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗
      ((sf.sp + 400#64) ↦₆₄ z0) ∗ (((sf.sp + 400#64) + 8#64) ↦₆₄ z1) ∗ TabG sf.sp ∗
      ((sf.sp + 160#64) ↦₆₄ dp) ∗ ((dp + BitVec.ofNat 64 (4 * c)) ↦₃₂ dv) ∗ F)
    target post hpc2 hrun2 hal2 ?_)
  · simp only [Inv_wp]
    rw [hsp2, ← sponge_bytes (sf.sp + 448#64) fs.1 hA1, BitVec.add_assoc]
    simp only [BitVec.reduceAdd]; ac_rfl
  intro s3 hpc3 hrun3 hal3 hsp3 hk3
  rw [hkk, hsp2, hx272]
  have hA2 : (Ref.keccakF (Sponge.pad fs.1 fs.2)).length = 25 :=
    Sponge.keccakF_length _ (by rw [Sponge.pad_length, hA1])
  obtain ⟨l0, l1, t, hlt⟩ : ∃ l0 l1 t, Ref.keccakF (Sponge.pad fs.1 fs.2) = l0 :: l1 :: t := by
    match Ref.keccakF (Sponge.pad fs.1 fs.2), hA2 with
    | l0 :: l1 :: t, _ => exact ⟨l0, l1, t, rfl⟩
  have ht23 : t.length = 23 := by rw [hlt] at hA2; simpa using hA2
  have hbytes : Xmss16.skC seed sk (BitVec.ofNat 32 L) tree (BitVec.ofNat 32 leaf) c =
      unpack64 l0 ++ unpack64 l1 := by
    refine Sig16.shake16_lanes _ sk l0 l1 t ?_
    have e : Sponge.absorbL (Sponge.absorbL (Sponge.zeroLanes, 0)
        (seed ++ (toSpec (BitVec.ofNat 32 L) tree 5#32 (BitVec.ofNat 32 leaf)
          (BitVec.ofNat 32 c) 0#32).bytes)) sk = fs := by
      rw [← hfin, ← hA]
    rw [e]; exact hlt
  have hs3 : s3.sp = sf.sp := by rw [hsp3, hsp2]
  rw [hlt, pointsToWords64_cons, pointsToWords64_cons, BitVec.add_assoc, BitVec.add_assoc]
  simp only [BitVec.reduceAdd]
  have hx283 : s3.readReg64 (.gpr 28#5) = BitVec.ofNat 64 c := by
    rw [hk3.1 28#5 (by decide), hk2.1 28#5 (by decide), hkf.1 28#5 (by decide), hx28]
  -- the NEON extraction and the digit
  refine sepWP_of_pre_eq ?_ (wneonP s3 l0 l1 z0 z1 dp dv c hc
    (((sf.sp + 672#64) ↦₆₄* t) ∗ ((sf.sp + 856#64) ↦₆₄ BitVec.ofNat 64 fs.2) ∗
      ((sf.sp + 448#64) ↦ₛ unpackL (fs.1 ++ [BitVec.ofNat 64 fs.2])) ∗
      ((sf.sp + 168#64) ↦₆₄ vl) ∗ rc ∗
      stackFrameAt sf.sp 176 ∗ ((sf.sp + 176#64) ↦ₛ sk) ∗
      At (sf.sp + 416#64) (BitVec.ofNat 32 L) tree 5#32 (BitVec.ofNat 32 leaf)
        (BitVec.ofNat 32 c) 0#32 ∗
      ((sf.sp + 152#64) ↦₆₄ tree) ∗
      ((sf.sp + 280#64) ↦ₛ seed) ∗ Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ F)
    target post hpc3 hrun3 hal3 hx283 ?_)
  · rw [hs3]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
  intro s4 c0 c1 hc0 hc1 hpc4 hrun4 hal4 hsp4 hx274 hk4
  subst c0 c1
  have hs4 : s4.sp = s.sp := by rw [hsp4, hs3, hspf]
  have hK : KeepRegsV KWF s s4 := by
    refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KWF, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h <;> subst h <;>
        rw [hk4.1 _ (by decide), hk3.1 _ (by decide), hk2.1 _ (by decide), hkf.1 _ (by decide)]
    · rw [hk4.2.2, hk3.2.2, hk2.2.2, hkf.2.2]
  have hx294 : s4.readReg64 (.gpr 29#5) = tree := by
    have h4 := hk4.2.1; have h3 := hk3.2.1; have h2 := hk2.2.1
    simp only [wp_norm] at h4 h3 h2
    rw [h4, h3, h2, hx29f]
  refine SepWP.weaken_pre ?_ (hnext s4 hpc4 hrun4 hal4 hs4 hx274
    (by rw [hk4.1 19#5 (by decide), hk3.1 19#5 (by decide), hx192, hspf])
    (by rw [hk4.1 20#5 (by decide), hk3.1 20#5 (by decide), hx202, hspf]) hx294 hK)
  rw [hbytes, Xmss16.words2, show (512 : Nat) = 176 + 336 from rfl, stackFrameAt_split s.sp 176 336,
    ← hspf, hs3]
  have hv : (unpackL (fs.1 ++ [BitVec.ofNat 64 fs.2])).length = 208 := by
    simp [unpackL_length, hA1]
  have h656 : (((sf.sp + 656#64) ↦₆₄ l0) ∗ ((sf.sp + 664#64) ↦₆₄ l1) ∗ ((sf.sp + 672#64) ↦₆₄* t) ∗
      ((sf.sp + 856#64) ↦₆₄ BitVec.ofNat 64 fs.2)) ⊢ memRegion (sf.sp + 656#64) 208 := by
    have := lanes_region (sf.sp + 656#64) (BitVec.ofNat 64 fs.2) (l0 :: l1 :: t) (by simp [ht23])
    rw [pointsToWords64_cons, pointsToWords64_cons, BitVec.add_assoc, BitVec.add_assoc,
      BitVec.add_assoc] at this
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] at this
    exact this
  refine ent2 h656 (pointsToBytes_entails_memRegion_of_length (a := sf.sp + 448#64) hv)
    (R := ((sf.sp + 400#64) ↦₆₄ l0) ∗ ((sf.sp + 408#64) ↦₆₄ l1) ∗ TabG sf.sp ∗
      ((sf.sp + 160#64) ↦₆₄ dp) ∗ ((dp + BitVec.ofNat 64 (4 * c)) ↦₃₂ dv) ∗
      ((sf.sp + 168#64) ↦₆₄ vl) ∗ ((sf.sp + 176#64) ↦ₛ sk) ∗
      At (sf.sp + 416#64) (BitVec.ofNat 32 L) tree 5#32 (BitVec.ofNat 32 leaf)
        (BitVec.ofNat 32 c) 0#32 ∗
      ((sf.sp + 152#64) ↦₆₄ tree) ∗
      ((sf.sp + 280#64) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt sf.sp 176 ∗
      stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ F) ?_ ?_
  · first | ac_rfl | (simp only [BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl)
  · simp only [BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl

end Harness.Shake.Sign16
