/-
The hypertree loop of `slh_verify_with::<Shake, 32>` (`0x23336c` to `0x2334ec`): layer `j` calls
`xmss_pk_from_sig::<32>` on the `j`-th XMSS signature, the node so far, the leaf and the tree,
then moves to the next layer (FIPS 205 Algorithm 13).
-/
import Harness.Shake.Ht32Head
import Harness.Shake.Ht16Loop
import Harness.Shake.Xpk32Ok
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Xmss16 Harness.Alloc Harness.Shake.Ht16

namespace Harness.Shake.Ht32

arm64_proof_prelude

/-- One layer as the binary computes it: state `(node, tree, leaf)`. -/
def htStep (seed htsig : List (BitVec 8)) (hp X : Nat) (st : List (BitVec 8) × Nat × Nat) (j : Nat) :
    List (BitVec 8) × Nat × Nat :=
  (Xpk32.rootP seed (BitVec.ofNat 32 j) (BitVec.ofNat 64 st.2.1) (BitVec.ofNat 32 st.2.2)
      (ProofLib.ByteSlice.slice htsig (j * X) X) (WDig32.wdig st.1) hp,
    st.2.1 >>> hp, st.2.1 % 2 ^ hp)

/-- What every layer reads and gives back. -/
abbrev Inv (sp seedp sigb : BitVec 64) (seed htsig : List (BitVec 8)) : SepProp :=
  (seedp ↦ₛ seed) ∗ (sigb ↦ₛ htsig) ∗ Tables ∗ TreeTyp ∗ rc ∗ stackFrameAt sp 1936

/-- The call to `xmss_pk_from_sig::<32>`. -/
theorem call_xpk32 (h : subroutine_ok Harness.Text.textProg 0x231500#64 Xpk32.xpk32Spec)
    (s : State) (out sigp msgp seedp : BitVec 64) (sig msg seed : List (BitVec 8))
    (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (hp off0 : Nat)
    (hseed : seed.length = 32) (hmsg : msg.length = 32) (hsig : 2144 + 32 * hp ≤ sig.length)
    (hsl : sig.length < 2 ^ 32) (hp0 : 0 < hp) (hhp : hp < 2 ^ 20) (hoff : off0 + 1800 ≤ 0x1000000)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x231500#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 hp)
    (hx2 : (s.readReg64 (.gpr 2#5)).truncate 32 = kp) (hx3 : s.readReg64 (.gpr 3#5) = sigp)
    (hx4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 sig.length)
    (hx5 : s.readReg64 (.gpr 5#5) = msgp) (hx6 : s.readReg64 (.gpr 6#5) = seedp)
    (hx7 : s.readReg64 (.gpr 7#5) = tree)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf → ∀ off : Nat,
      off0 ≤ off → off ≤ 0x1000000 → off ≤ off0 + 1800 →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ Xpk32.rootP seed layer tree kp sig (WDig32.wdig msg) hp) ∗ (msgp ↦ₛ msg) ∗
         (seedp ↦ₛ seed) ∗ (sigp ↦ₛ sig) ∗ (s.sp ↦₃₂ layer) ∗
         Tables ∗ TreeTyp ∗ rc ∗
         memRegion (0x244638#64 + BitVec.ofNat 64 off0) (off - off0) ∗ HeapAt off ∗
         stackFrameAt s.sp 1936 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 32 ∗ (msgp ↦ₛ msg) ∗ (seedp ↦ₛ seed) ∗ (sigp ↦ₛ sig) ∗ (s.sp ↦₃₂ layer) ∗
       Tables ∗ TreeTyp ∗ rc ∗ HeapAt off0 ∗ stackFrameAt s.sp 1936 ∗ F) post := by
  refine SepWP.call_subroutine_frame h
    (x := (out, sigp, msgp, seedp, sig, msg, seed, layer, tree, kp, hp, off0)) (F := F)
    hpc hrun hal hlr ?_ ?_ ?_ ?_
  · intro R hm'
    simp only [Xpk32.xpk32Spec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hseed, hmsg, hsig, hsl, hp0, hhp, hoff⟩,
      by simpa only [sepConj_assoc] using hm'⟩
  · intro R' sf _ h
    simp only [Xpk32.xpk32Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [Xpk32.xpk32Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    simp only [Xpk32.xpk32Spec, sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc]
    refine SepWP.exists_elim fun off => ?_
    rw [Xpk32.tables_fold, Xpk32.heap_fold]
    have key : SepWP Harness.Text.textProg target sf
        (⌜off0 ≤ off ∧ off ≤ 0x1000000 ∧ off ≤ off0 + 1800⌝ ∗
          ((out ↦ₛ Xpk32.rootP seed layer tree kp sig (WDig32.wdig msg) hp) ∗ (msgp ↦ₛ msg) ∗
           (seedp ↦ₛ seed) ∗ (sigp ↦ₛ sig) ∗ (s.sp ↦₃₂ layer) ∗
           Tables ∗ TreeTyp ∗ rc ∗
           memRegion (0x244638#64 + BitVec.ofNat 64 off0) (off - off0) ∗ HeapAt off ∗
           stackFrameAt s.sp 1936 ∗ F)) post :=
      SepWP.pure_elim fun ⟨h1, h2, h3⟩ => hnext sf hpc' hrun' hal' hsp' hcs off h1 h2 h3
    exact sepWP_of_pre_eq (by ac_rfl) key

set_option maxHeartbeats 32600000 in
/-- One layer of the loop from `0x23336c`. -/
theorem vstep (hx : subroutine_ok Harness.Text.textProg 0x231500#64 Xpk32.xpk32Spec)
    (s : State) (seedp sigb : BitVec 64) (seed htsig node : List (BitVec 8)) (l0 : BitVec 32)
    (hseed : seed.length = 32) (hnode : node.length = 32)
    (j d X R hp t leaf off0 off : Nat)
    (hjd : j < d) (hd : d < 2 ^ 32) (hXd : d * X ≤ R) (hR64 : R < 2 ^ 64)
    (hsig : d * X ≤ htsig.length) (hX : X = 2144 + 32 * hp) (hp0 : 0 < hp) (hp32 : hp ≤ 32)
    (ht : t < 2 ^ 64) (hoff1 : off0 ≤ off) (hoff2 : off + 1800 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x23336c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 X)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (j * X))
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 j)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 R)
    (hx24 : s.readReg64 (.gpr 24#5) = sigb)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 leaf)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 t)
    (hx21 : s.readReg64 (.gpr 21#5) = seedp)
    (hx28 : s.readReg64 (.gpr 28#5) = s.sp + 160#64)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d)
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (2 ^ hp - 1))
    (hnext : ∀ s' : State, s'.pc = (if j + 1 = d then 0x2334ec#64 else 0x23336c#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (j + 1) →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 ((j + 1) * X) →
      s'.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (t % 2 ^ hp) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (t >>> hp) →
      KeepRegsV KT s s' → ∀ off' : Nat, off ≤ off' → off' ≤ off + 1800 →
      SepWP Harness.Text.textProg target s'
        ((s.sp ↦₃₂ BitVec.ofNat 32 j) ∗
         ((s.sp + 128#64) ↦ₛ (htStep seed htsig hp X (node, t, leaf) j).1) ∗
         memRegion (s.sp + 160#64) 32 ∗ Used off0 off' ∗ Inv s.sp seedp sigb seed htsig ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((s.sp ↦₃₂ l0) ∗ ((s.sp + 128#64) ↦ₛ node) ∗ memRegion (s.sp + 160#64) 32 ∗
       Used off0 off ∗ Inv s.sp seedp sigb seed htsig ∗ F) post := by
  have hjX : (j + 1) * X ≤ d * X := Nat.mul_le_mul_right X hjd
  have hsl : (ProofLib.ByteSlice.slice htsig (j * X) X).length = X :=
    ProofLib.ByteSlice.slice_length htsig (j * X) X (by rw [Nat.succ_mul] at hjX; omega)
  have hX32 : X < 2 ^ 32 := by omega
  have hfoc : j * X + X ≤ htsig.length := by rw [Nat.succ_mul] at hjX; omega
  simp only [Used, Inv]
  rw [pointsToBytes_focus sigb htsig (j * X) X hfoc]
  refine vhead s sigb j X R hp l0 (by rw [Nat.succ_mul] at hjX; omega) hR64
    (by omega) (by omega) _ target post hpc hrun hal hx20 hx23 hx25 hx27 hx24 hx19 ?_
  intro s1 hpc1 hrun1 hal1 hsp1 hlr1 e0 e1 e2 e3 e4 e5 e6 e7 hk1
  rw [← hsp1]
  wp_reframe [memRegion (s1.sp + 160#64) 32, (s1.sp + 128#64) ↦ₛ node, seedp ↦ₛ seed,
    (sigb + BitVec.ofNat 64 (j * X)) ↦ₛ ProofLib.ByteSlice.slice htsig (j * X) X,
    s1.sp ↦₃₂ BitVec.ofNat 32 j, Tables, TreeTyp, rc, HeapAt off,
    stackFrameAt s1.sp 1936]
  simp only [sepConj_assoc]
  rw [Xpk32.tables_fold, Xpk32.heap_fold]
  refine call_xpk32 hx s1 (s1.sp + 160#64) (sigb + BitVec.ofNat 64 (j * X))
    (s1.sp + 128#64) seedp (ProofLib.ByteSlice.slice htsig (j * X) X) node seed (BitVec.ofNat 32 j)
    (BitVec.ofNat 64 t) (BitVec.ofNat 32 leaf) hp off hseed hnode (by omega) (by omega) hp0
    (by omega) hoff2 _ _ target post hpc1 hrun1 hal1 hlr1 (by rw [e0, hsp1]) e1
    (by rw [e2, hx2, trunc64]) e3 (by rw [e4, hsl]) (by rw [e5, hsp1]) (by rw [e6, hx21])
    (by rw [e7, hx22]) ?_
  intro sf hpcf hrunf half hspf hcsf off' h1 h2 h3
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcsf
  rw [← hspf]
  wp_reframe [(sf.sp + 128#64) ↦ₛ node,
    (sf.sp + 160#64) ↦ₛ Xpk32.rootP seed (BitVec.ofNat 32 j) (BitVec.ofNat 64 t)
      (BitVec.ofNat 32 leaf) (ProofLib.ByteSlice.slice htsig (j * X) X) (WDig32.wdig node) hp]
  simp only [sepConj_assoc]
  try rw [Xpk32.tables_fold]
  refine vtail sf _ node (Xpk32.rootP_length _ _ _ _ _ _ _) hnode j d X t hp
    (by omega) hd (by omega) ht hp32 _ target post hpcf hrunf half
    (by rw [c28, hk1.1 28#5 (by decide), hx28, hspf, hsp1])
    (by rw [c25, hk1.1 25#5 (by decide), hx25]) (by rw [c23, hk1.1 23#5 (by decide), hx23])
    (by rw [c20, hk1.1 20#5 (by decide), hx20]) (by rw [c22, hk1.1 22#5 (by decide), hx22])
    (by rw [c19, hk1.1 19#5 (by decide), hx19])
    (by rw [show sf.readReg64 (.gpr 29#5) = s1.readReg64 (.gpr 29#5) from cfp,
      hk1.1 29#5 (by decide), hx29]) (by rw [c26, hk1.1 26#5 (by decide), hx26]) ?_
  intro s' hpc' hrun' hal' hsp' g25 g23 g2 g22 hk'
  refine SepWP.weaken_pre ?_ (hnext s' hpc' hrun' hal' (hsp'.trans (hspf.trans hsp1)) g25 g23 g2 g22
    ?_ off' h1 h3)
  · rw [hspf, hsp1]
    simp only [Used, Inv, htStep]
    rw [pointsToBytes_focus sigb htsig (j * X) X hfoc, ← heap_acc off0 off off' hoff1 h1 h2]
    sep_frame_apply entails_frame_left (pointsToBytes_entails_memRegion_of_length
      (a := s.sp + 160#64) (n := 32) (Xpk32.rootP_length _ _ _ _ _ _ _))
    sep_entail
  · refine ⟨fun r hr => ?_, trivial, hk'.2.2.trans (cv.trans hk1.2.2)⟩
    rw [hk'.1 r hr]
    simp only [KT, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h <;> subst h
    · rw [c19, hk1.1 _ (by decide)]
    · rw [c20, hk1.1 _ (by decide)]
    · rw [c21, hk1.1 _ (by decide)]
    · rw [c24, hk1.1 _ (by decide)]
    · rw [c26, hk1.1 _ (by decide)]
    · rw [c27, hk1.1 _ (by decide)]
    · rw [c28, hk1.1 _ (by decide)]
    · rw [show sf.readReg64 (.gpr 29#5) = s1.readReg64 (.gpr 29#5) from cfp, hk1.1 _ (by decide)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- The hypertree loop from `0x23336c` for the `rem ≥ 1` layers `j, …, d - 1`. -/
theorem vloop (hx : subroutine_ok Harness.Text.textProg 0x231500#64 Xpk32.xpk32Spec)
    (s : State) (seedp sigb : BitVec 64) (seed htsig node : List (BitVec 8)) (l0 : BitVec 32)
    (hseed : seed.length = 32) (hnode : node.length = 32)
    (j rem d X R hp t leaf off0 off : Nat)
    (hrem : 0 < rem) (hjd : j + rem = d) (hd : d < 2 ^ 32) (hXd : d * X ≤ R) (hR64 : R < 2 ^ 64)
    (hsig : d * X ≤ htsig.length) (hX : X = 2144 + 32 * hp) (hp0 : 0 < hp) (hp32 : hp ≤ 32)
    (ht : t < 2 ^ 64) (hoff1 : off0 ≤ off) (hoff2 : off + 1800 * rem ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x23336c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 X)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (j * X))
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 j)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 R)
    (hx24 : s.readReg64 (.gpr 24#5) = sigb)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 leaf)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 t)
    (hx21 : s.readReg64 (.gpr 21#5) = seedp)
    (hx28 : s.readReg64 (.gpr 28#5) = s.sp + 160#64)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d)
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (2 ^ hp - 1))
    (hnext : ∀ s' : State, s'.pc = 0x2334ec#64 →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp → KeepRegsV KT s s' →
      ∀ off' : Nat, off ≤ off' → off' ≤ off + 1800 * rem →
      SepWP Harness.Text.textProg target s'
        ((s.sp ↦₃₂ BitVec.ofNat 32 (j + rem - 1)) ∗
         ((s.sp + 128#64) ↦ₛ ((List.range' j rem).foldl (htStep seed htsig hp X) (node, t, leaf)).1) ∗
         memRegion (s.sp + 160#64) 32 ∗ Used off0 off' ∗ Inv s.sp seedp sigb seed htsig ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((s.sp ↦₃₂ l0) ∗ ((s.sp + 128#64) ↦ₛ node) ∗ memRegion (s.sp + 160#64) 32 ∗
       Used off0 off ∗ Inv s.sp seedp sigb seed htsig ∗ F) post := by
  obtain ⟨r, rfl⟩ : ∃ r, rem = r + 1 := ⟨rem - 1, by omega⟩
  refine vstep hx s seedp sigb seed htsig node l0 hseed hnode j d X R hp t leaf off0 off
    (by omega) hd hXd hR64 hsig hX hp0 hp32 ht hoff1 (by omega) F target post hpc hrun hal
    hx20 hx23 hx25 hx27 hx24 hx19 hx2 hx22 hx21 hx28 hx26 hx29 ?_
  intro s' hpc' hrun' hal' hsp' g25 g23 g2 g22 hk' off' h1 h2
  have hlen := Xpk32.rootP_length seed (BitVec.ofNat 32 j) (BitVec.ofNat 64 t) (BitVec.ofNat 32 leaf)
    (ProofLib.ByteSlice.slice htsig (j * X) X) (WDig32.wdig node) hp
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [if_pos (by omega)] at hpc'
    refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' hsp' hk' off' h1 (by omega))
    rw [show j + (0 + 1) - 1 = j by omega]
    rfl
  · rw [if_neg (by omega)] at hpc'
    refine vloop hx s' seedp sigb seed htsig (htStep seed htsig hp X (node, t, leaf) j).1
      (BitVec.ofNat 32 j) hseed hlen (j + 1) r d X R hp (t >>> hp) (t % 2 ^ hp)
      off0 off' hr (by omega) hd hXd hR64 hsig hX hp0 hp32
      (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) ht) (by omega) (by omega) F target post hpc' hrun' hal'
      (by rw [hk'.1 20#5 (by decide), hx20]) g23 g25 (by rw [hk'.1 27#5 (by decide), hx27])
      (by rw [hk'.1 24#5 (by decide), hx24]) (by rw [hk'.1 19#5 (by decide), hx19]) g2 g22
      (by rw [hk'.1 21#5 (by decide), hx21]) (by rw [hk'.1 28#5 (by decide), hx28, hsp'])
      (by rw [hk'.1 26#5 (by decide), hx26]) (by rw [hk'.1 29#5 (by decide), hx29]) ?_
      |> sepWP_of_pre_eq (by rw [hsp'])
    intro s'' hpc'' hrun'' hal'' hsp'' hk'' off'' h1' h2'
    refine sepWP_of_pre_eq ?_ (hnext s'' hpc'' hrun'' hal'' (hsp''.trans hsp') (hk'.trans hk'')
      off'' (by omega) (by omega))
    rw [hsp', List.range'_succ, List.foldl_cons, show j + 1 + r - 1 = j + (r + 1) - 1 by omega]
    rfl
termination_by rem
decreasing_by omega

end Harness.Shake.Ht32
