/-
`slh_sign_internal::<16>`'s WOTS+ chain step `j` of chain `c` in the hypertree loop (`0x22a928` to
the `b.ne` at `0x22aa68`): the `WOTS_HASH` address, `start::<16>`, the absorb of the chain value
at `sp + 0x190`, `finish`, and the NEON extraction of `F(PK.seed, ADRS, m)` back into `sp + 0x190`.
-/
import Harness.Shake.Sign16WPrf
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Thash16 Harness.Shake.Start16

namespace Harness.Shake.Sign16

arm64_proof_prelude

/-- One entailment inside a separated conjunction, up to rearrangement. -/
theorem ent1 {A1 B1 L Rt : SepProp} {R : SepProp} (h1 : A1 ⊢ B1)
    (hl : L = A1 ∗ R) (hr : B1 ∗ R = Rt) : L ⊢ Rt := by
  rw [hl, ← hr]
  exact sepConj_mono_left h1

/-- What a chain step keeps (`x19` and `x21` are reported separately). -/
abbrev KWS : List (BitVec 5) := [20#5, 22#5, 23#5, 24#5, 25#5, 27#5, 28#5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
theorem wstep (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 start16Spec)
    (s : State) (seed m : List (BitVec 8)) (hseed : seed.length = 16) (hm : m.length = 16)
    (L c leaf j dg : Nat) (hj : j < dg) (hdg : dg < 2 ^ 32) (tree o0 : BitVec 64)
    (o1 o2 o3 o4 o5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a928#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = s.sp + 448#64)
    (hx21 : s.readReg64 (.gpr 21#5) = s.sp + 400#64)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 L)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 leaf)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 j)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 dg)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 c)
    (hx29 : s.readReg64 (.gpr 29#5) = tree)
    (hnext : ∀ sf : State, sf.pc = (if j + 1 = dg then 0x22aa6c#64 else 0x22a928#64) →
      sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 19#5) = s.sp + 448#64 → sf.readReg64 (.gpr 21#5) = s.sp + 400#64 →
      sf.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (j + 1) →
      sf.readReg64 (.gpr 29#5) = tree → KeepRegsV KWS s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 400#64) ↦ₛ Xmss16.Fh seed (BitVec.ofNat 32 L) tree (BitVec.ofNat 32 leaf)
            (BitVec.ofNat 32 c) (BitVec.ofNat 32 j) m) ∗
         memRegion (s.sp + 448#64) 208 ∗ memRegion (s.sp + 656#64) 208 ∗
         At (s.sp + 416#64) (BitVec.ofNat 32 L) tree 0#32 (BitVec.ofNat 32 leaf)
           (BitVec.ofNat 32 c) (BitVec.ofNat 32 j) ∗
         ((s.sp + 152#64) ↦₆₄ tree) ∗ ((s.sp + 280#64) ↦ₛ seed) ∗ TabG s.sp ∗
         Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 400#64) ↦ₛ m) ∗ memRegion (s.sp + 448#64) 208 ∗
       memRegion (s.sp + 656#64) 208 ∗ Xmss16.Cells (s.sp + 416#64) o0 o1 o2 o3 o4 o5 ∗
       ((s.sp + 152#64) ↦₆₄ tree) ∗ ((s.sp + 280#64) ↦ₛ seed) ∗ TabG s.sp ∗
       Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  generalize hA : result seed (BitVec.ofNat 32 L) tree 0#32 (BitVec.ofNat 32 leaf)
    (BitVec.ofNat 32 c) (BitVec.ofNat 32 j) = res
  -- the setup and `start`
  refine sepWP_of_pre_eq ?_ (wcpro h16 s seed hseed L c leaf j tree o0 o1 o2 o3 o4 o5
    (((s.sp + 400#64) ↦ₛ m) ∗ memRegion (s.sp + 656#64) 208 ∗ ((s.sp + 152#64) ↦₆₄ tree) ∗
      TabG s.sp ∗ F)
    target post hpc hrun hal hx23 hx25 hx26 hx28 hx29 ?_)
  · ac_rfl
  intro sf hpcf hrunf half hspf hx8f hx29f hkf
  rw [hA] at hx8f ⊢
  rw [← hspf, show (512 : Nat) = 176 + 336 from rfl, stackFrameAt_split sf.sp 176 336]
  have hA0 : res.1.length = 25 := by rw [← hA]; exact result_length _ _ _ _ _ _ _
  have hk0 : res.2 < 136 := by rw [← hA]; exact Sponge.absorbL_pos _ _ (by decide)
  have hx21f : sf.readReg64 (.gpr 21#5) = sf.sp + 400#64 := by
    rw [hkf.1 21#5 (by decide), hx21, hspf]
  have hx19f : sf.readReg64 (.gpr 19#5) = sf.sp + 448#64 := by
    rw [hkf.1 19#5 (by decide), hx19, hspf]
  -- the absorb of the chain value
  refine sepWP_of_pre_eq ?_ (wc_loop m hm 15 sf (sf.sp + 448#64) (sf.sp + 400#64) res.1 res.2 0
    (memRegion (sf.sp + 656#64) 208 ∗
      At (sf.sp + 416#64) (BitVec.ofNat 32 L) tree 0#32 (BitVec.ofNat 32 leaf)
        (BitVec.ofNat 32 c) (BitVec.ofNat 32 j) ∗
      ((sf.sp + 152#64) ↦₆₄ tree) ∗ ((sf.sp + 280#64) ↦ₛ seed) ∗ Tables ∗
      stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ TabG sf.sp ∗ F)
    target post hA0 hk0 rfl rfl hpcf hrunf half (by rw [hx8f]) (by rw [hx29f]) hx21f hx19f ?_)
  · simp only [Inv_wc]; ac_rfl
  intro s2 hpc2 hrun2 hal2 hsp2 hx82 hx212 hx192 hk2
  simp only [List.drop_zero] at hx82
  simp only [List.drop_zero]
  generalize hfin : Sponge.absorbL (res.1, res.2) m = fs at *
  have hA1 : fs.1.length = 25 := by rw [← hfin]; exact Sponge.absorbL_length _ _ hA0
  have hfp : fs.2 < 136 := by rw [← hfin]; exact Sponge.absorbL_pos _ _ hk0
  have hkk : (BitVec.ofNat 64 fs.2).toNat = fs.2 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  -- `finish`
  refine sepWP_of_pre_eq ?_ (wfinC hmc s2 fs.1 hA1 (BitVec.ofNat 64 fs.2)
    (by rw [hkk]; exact hfp)
    (((sf.sp + 400#64) ↦ₛ m) ∗
      At (sf.sp + 416#64) (BitVec.ofNat 32 L) tree 0#32 (BitVec.ofNat 32 leaf)
        (BitVec.ofNat 32 c) (BitVec.ofNat 32 j) ∗
      ((sf.sp + 152#64) ↦₆₄ tree) ∗ ((sf.sp + 280#64) ↦ₛ seed) ∗ Tables ∗
      stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ TabG sf.sp ∗ F)
    target post hpc2 hrun2 hal2 ?_)
  · simp only [Inv_wc]
    rw [hsp2, ← sponge_bytes (sf.sp + 448#64) fs.1 hA1, BitVec.add_assoc]
    simp only [BitVec.reduceAdd]; ac_rfl
  intro s3 hpc3 hrun3 hal3 hsp3 hk3
  rw [hkk, hsp2]
  have hA2 : (Ref.keccakF (Sponge.pad fs.1 fs.2)).length = 25 :=
    Sponge.keccakF_length _ (by rw [Sponge.pad_length, hA1])
  obtain ⟨l0, l1, t, hlt⟩ : ∃ l0 l1 t, Ref.keccakF (Sponge.pad fs.1 fs.2) = l0 :: l1 :: t := by
    match Ref.keccakF (Sponge.pad fs.1 fs.2), hA2 with
    | l0 :: l1 :: t, _ => exact ⟨l0, l1, t, rfl⟩
  have ht23 : t.length = 23 := by rw [hlt] at hA2; simpa using hA2
  have hbytes : Xmss16.Fh seed (BitVec.ofNat 32 L) tree (BitVec.ofNat 32 leaf)
      (BitVec.ofNat 32 c) (BitVec.ofNat 32 j) m = unpack64 l0 ++ unpack64 l1 := by
    refine Sig16.shake16_lanes _ m l0 l1 t ?_
    have e : Sponge.absorbL (Sponge.absorbL (Sponge.zeroLanes, 0)
        (seed ++ (toSpec (BitVec.ofNat 32 L) tree 0#32 (BitVec.ofNat 32 leaf)
          (BitVec.ofNat 32 c) (BitVec.ofNat 32 j)).bytes)) m = fs := by
      rw [← hfin, ← hA]
    rw [e]; exact hlt
  have hs3 : s3.sp = sf.sp := by rw [hsp3, hsp2]
  rw [hlt, pointsToWords64_cons, pointsToWords64_cons, BitVec.add_assoc, BitVec.add_assoc]
  simp only [BitVec.reduceAdd]
  have hx263 : s3.readReg64 (.gpr 26#5) = BitVec.ofNat 64 j := by
    rw [hk3.1 26#5 (by decide), hk2.1 26#5 (by decide), hkf.1 26#5 (by decide), hx26]
  have hx273 : s3.readReg64 (.gpr 27#5) = BitVec.ofNat 64 dg := by
    rw [hk3.1 27#5 (by decide), hk2.1 27#5 (by decide), hkf.1 27#5 (by decide), hx27]
  -- the old chain value as two words
  refine SepWP.weaken_pre (ent1 (pointsToBytes_entails_memRegion_of_length
    (a := sf.sp + 400#64) hm)
    (R := ((sf.sp + 656#64) ↦₆₄ l0) ∗ ((sf.sp + 664#64) ↦₆₄ l1) ∗ ((sf.sp + 672#64) ↦₆₄* t) ∗
      ((sf.sp + 856#64) ↦₆₄ BitVec.ofNat 64 fs.2) ∗
      ((sf.sp + 448#64) ↦ₛ unpackL (fs.1 ++ [BitVec.ofNat 64 fs.2])) ∗ rc ∗
      stackFrameAt sf.sp 176 ∗
      At (sf.sp + 416#64) (BitVec.ofNat 32 L) tree 0#32 (BitVec.ofNat 32 leaf)
        (BitVec.ofNat 32 c) (BitVec.ofNat 32 j) ∗
      ((sf.sp + 152#64) ↦₆₄ tree) ∗ ((sf.sp + 280#64) ↦ₛ seed) ∗ Tables ∗
      stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ TabG sf.sp ∗ F)
    (by ac_rfl) rfl) ?_
  refine sepWP_region16 _ _ fun z0 z1 => ?_
  -- the NEON extraction, the step counter
  refine sepWP_of_pre_eq ?_ (wneonC s3 l0 l1 z0 z1 tree j dg hj hdg
    (((sf.sp + 672#64) ↦₆₄* t) ∗ ((sf.sp + 856#64) ↦₆₄ BitVec.ofNat 64 fs.2) ∗
      ((sf.sp + 448#64) ↦ₛ unpackL (fs.1 ++ [BitVec.ofNat 64 fs.2])) ∗ rc ∗
      stackFrameAt sf.sp 176 ∗
      At (sf.sp + 416#64) (BitVec.ofNat 32 L) tree 0#32 (BitVec.ofNat 32 leaf)
        (BitVec.ofNat 32 c) (BitVec.ofNat 32 j) ∗
      ((sf.sp + 280#64) ↦ₛ seed) ∗ Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ F)
    target post hpc3 hrun3 hal3 hx263 hx273 ?_)
  · rw [hs3]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
  intro s4 c0 c1 hc0 hc1 hpc4 hrun4 hal4 hsp4 hx264 hx294 hk4
  subst c0 c1
  have hs4 : s4.sp = s.sp := by rw [hsp4, hs3, hspf]
  have hK : KeepRegsV KWS s s4 := by
    refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KWS, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h <;> subst h <;>
        rw [hk4.1 _ (by decide), hk3.1 _ (by decide), hk2.1 _ (by decide), hkf.1 _ (by decide)]
    · rw [hk4.2.2, hk3.2.2, hk2.2.2, hkf.2.2]
  refine SepWP.weaken_pre ?_ (hnext s4 hpc4 hrun4 hal4 hs4
    (by rw [hk4.1 19#5 (by decide), hk3.1 19#5 (by decide), hx192, hspf])
    (by rw [hk4.1 21#5 (by decide), hk3.1 21#5 (by decide), hx212, hspf]) hx264 hx294 hK)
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
      ((sf.sp + 152#64) ↦₆₄ tree) ∗
      At (sf.sp + 416#64) (BitVec.ofNat 32 L) tree 0#32 (BitVec.ofNat 32 leaf)
        (BitVec.ofNat 32 c) (BitVec.ofNat 32 j) ∗
      ((sf.sp + 280#64) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt sf.sp 176 ∗
      stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ F) ?_ ?_
  · first | ac_rfl | (simp only [BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl)
  · simp only [BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl

end Harness.Shake.Sign16
