/-
`slh_verify_with::<Shake, 24>` from `fors_pk_from_sig`'s return (`0x232f5c`) to its own return: the
hypertree loop, the compare with `PK.root` (`memcmp`), the epilogue.
-/
import Harness.Shake.Vfy24Ret
import Harness.Shake.Ht24Loop
import Harness.Shake.Vfy16Init
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Xmss16 Harness.Alloc
open Harness.Shake.Vfy16 (mask_eq)

namespace Harness.Shake.Vfy24

arm64_proof_prelude

/-- What the loop setup leaves alone. -/
abbrev KI24 : List (BitVec 5) := [19#5, 20#5, 24#5, 26#5, 27#5]

set_option maxHeartbeats 16000000 in
/-- `0x232f5c`: `d > 0`, so on to the loop at `0x232f8c` with layer 0, offset 0, the hypertree
signature at `0x124468a + |SIG_FORS|`, `PK.seed` in `x21`, scratch at `sp + 0x98`, mask `2^hp - 1`
in `x29`, and the leaf in `x2`. -/
theorem vinit (s : State) (d fs hp leaf : Nat) (hd : 0 < d) (hd32 : d < 2 ^ 32)
    (hhp : hp < 64) (hl : leaf < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232f5c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 fs)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d)
    (hx28 : s.readReg64 (.gpr 28#5) = 18446744073709551615#64 <<< ((BitVec.ofNat 64 hp).toNat % 64))
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 leaf)
    (hnext : ∀ s' : State, s'.pc = 0x232f8c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 2#5) = BitVec.ofNat 64 leaf →
      s'.readReg64 (.gpr 21#5) = 0x1244642#64 →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 23#5) = 0x124468a#64 + BitVec.ofNat 64 fs →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 28#5) = s.sp + 152#64 →
      s'.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (2 ^ hp - 1) →
      KeepRegsV KI24 s s' →
      SepWP Harness.Text.textProg target s' F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := vfy24_hasCode
  have hz : (BitVec.ofNat 32 d == 0#32) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
  wp_sym_steps 1
  try simp only [hz, Bool.false_eq_true, ite_false]
  wp_sym_steps 11
  rw [mask_eq hp hhp]
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]; bv_omega) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KI24, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]

theorem fold_len24 (seed htsig : List (BitVec 8)) (hp X : Nat) :
    ∀ (js : List Nat) (st : List (BitVec 8) × Nat × Nat), st.1.length = 24 →
      (js.foldl (Ht24.htStep seed htsig hp X) st).1.length = 24
  | [], _, h => h
  | j :: js, st, _ => by
    rw [List.foldl_cons]
    exact fold_len24 seed htsig hp X js _ (Xpk24.rootP_length _ _ _ _ _ _ _)

set_option maxHeartbeats 64000000 in
/-- `0x232f5c` to the return: `d > 0` layers, then `x0 = 1` exactly when the last node is
`PK.root`. -/
theorem vfin (hmc : MemcmpOk) (hx : subroutine_ok Harness.Text.textProg 0x22ee88#64 Xpk24.xpk24Spec)
    (s : State) (r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 w : BitVec 64)
    (seed htsig node : List (BitVec 8)) (hseed : seed.length = 24) (hnode : node.length = 24)
    (root : List (BitVec 8)) (hroot : root.length = 24)
    (d X R hp t l fs off0 off : Nat)
    (hd0 : 0 < d) (hd : d < 2 ^ 32) (hXd : d * X ≤ R) (hR64 : R < 2 ^ 64)
    (hsig : d * X ≤ htsig.length) (hX : X = 1224 + 24 * hp) (hp0 : 0 < hp) (hp32 : hp ≤ 32)
    (ht : t < 2 ^ 64) (hl : l < 2 ^ 32) (hoff1 : off0 ≤ off) (hoff2 : off + 1400 * d ≤ 0x1000000)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232f5c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 X)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 fs)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 t)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 R)
    (hx28 : s.readReg64 (.gpr 28#5) = 18446744073709551615#64 <<< ((BitVec.ofNat 64 hp).toNat % 64))
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 l)
    (hnext : ∀ s' : State, s'.pc = r30 → s'.status = .Running → s'.sp = s.sp + 272#64 →
      s'.readReg64 (.gpr 0#5) =
        (if ((List.range' 0 d).foldl (Ht24.htStep seed htsig hp X) (node, t, l)).1 = root then 1#64
          else 0#64) →
      s'.readReg64 (.gpr 19#5) = r19 → s'.readReg64 (.gpr 20#5) = r20 →
      s'.readReg64 (.gpr 21#5) = r21 → s'.readReg64 (.gpr 22#5) = r22 →
      s'.readReg64 (.gpr 23#5) = r23 → s'.readReg64 (.gpr 24#5) = r24 →
      s'.readReg64 (.gpr 25#5) = r25 → s'.readReg64 (.gpr 26#5) = r26 →
      s'.readReg64 (.gpr 27#5) = r27 → s'.readReg64 (.gpr 28#5) = r28 →
      s'.readReg64 (.gpr 29#5) = r29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      ∀ off' : Nat, off ≤ off' → off' ≤ off + 1400 * d →
      post s' (Saved (s.sp + 272#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
        (s.sp ↦₃₂ BitVec.ofNat 32 (0 + d - 1)) ∗ ((s.sp + 4#64) ↦₃₂ w.extractLsb' 32 32) ∗
        ((s.sp + 128#64) ↦ₛ ((List.range' 0 d).foldl (Ht24.htStep seed htsig hp X) (node, t, l)).1) ∗
        memRegion (s.sp + 152#64) 24 ∗ Ht16.Used off0 off' ∗
        Ht24.Inv s.sp 0x1244642#64 (0x124468a#64 + BitVec.ofNat 64 fs) seed htsig ∗
        ((s.sp + 48#64) ↦ₛ root) ∗ F)) :
    SepWP Harness.Text.textProg r30 s
      (Saved (s.sp + 272#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
        (s.sp ↦₆₄ w) ∗ ((s.sp + 128#64) ↦ₛ node) ∗ memRegion (s.sp + 152#64) 24 ∗
        Ht16.Used off0 off ∗ Ht24.Inv s.sp 0x1244642#64 (0x124468a#64 + BitVec.ofNat 64 fs) seed htsig ∗
        ((s.sp + 48#64) ↦ₛ root) ∗ F) post := by
  refine vinit s d fs hp l hd0 hd (by omega) hl _ _ post hpc hrun hal hx23 hx26 hx28 hx29 ?_
  intro s1 hpc1 hrun1 hal1 hsp1 g2 g21 g22 g23 g25 g28 g29 hk1
  rw [pointsTo64_split32 s.sp w, ← hsp1]
  refine sepWP_of_pre_eq ?_ (Ht24.vloop hx s1 0x1244642#64 (0x124468a#64 + BitVec.ofNat 64 fs) seed
    htsig node (w.extractLsb' 0 32) hseed hnode 0 d d X R hp t l off0 off hd0 (by omega) hd hXd hR64
    hsig hX hp0 hp32 ht hoff1 hoff2
    (((s1.sp + 4#64) ↦₃₂ w.extractLsb' 32 32) ∗
      Saved (s1.sp + 272#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
      ((s1.sp + 48#64) ↦ₛ root) ∗ F)
    r30 post hpc1 hrun1 hal1 (by rw [hk1.1 20#5 (by decide), hx20])
    (by rw [g22]; simp) g25 (by rw [hk1.1 27#5 (by decide), hx27]) g23
    (by rw [hk1.1 19#5 (by decide), hx19]) g2 (by rw [hk1.1 24#5 (by decide), hx24]) g21
    (by rw [g28, hsp1]) (by rw [hk1.1 26#5 (by decide), hx26]) g29 ?_)
  · ac_rfl
  intro s2 hpc2 hrun2 hal2 hsp2 hk2 off' h1 h2
  have hfin := fold_len24 seed htsig hp X (List.range' 0 d) (node, t, l) hnode
  rw [← hsp2]
  refine sepWP_of_pre_eq ?_ (vcmp hmc s2 _ root hfin hroot r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30
    ((s2.sp ↦₃₂ BitVec.ofNat 32 (0 + d - 1)) ∗ memRegion (s2.sp + 152#64) 24 ∗ Ht16.Used off0 off' ∗
      Ht24.Inv s2.sp 0x1244642#64 (0x124468a#64 + BitVec.ofNat 64 fs) seed htsig ∗
      ((s2.sp + 4#64) ↦₃₂ w.extractLsb' 32 32) ∗
      F)
    post hpc2 hrun2 hal2 ?_)
  · ac_rfl
  intro s3 hpc3 hrun3 hsp3 h0 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 hv3
  have hs : s2.sp = s.sp := by rw [hsp2, hsp1]
  refine cast (congrArg (post s3) ?_) (hnext s3 hpc3 hrun3 (by rw [hsp3, hs]) h0
    e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 (by rw [hv3, hk2.2.2, hk1.2.2]) off' h1 h2)
  rw [hs]; ac_rfl

end Harness.Shake.Vfy24
