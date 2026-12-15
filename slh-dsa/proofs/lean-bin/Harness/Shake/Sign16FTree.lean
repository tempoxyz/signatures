/-
`slh_sign_internal_with::<Shake, 16>`: one FORS tree of the signature (`0x22ad60` on): the
secret-key value of leaf `i·2^a + ds[i]` from `thash` appended to the signature, then the
authentication path.
-/
import Harness.Shake.Sign16FAuth
import Harness.Shake.Sign16B2bLib
import Harness.Shake.Fpk16Tree
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Alloc
  Harness.Adrs

namespace Harness.Shake.Sign16

arm64_proof_prelude

/-- The `i`-th digit of the encoded `Vec<u32>` as its own cell. -/
theorem enc_focus' (dp : BitVec 64) (ds : List Nat) (i : Nat) (h : i < ds.length) :
    (dp ↦ₛ B2.enc ds) =
      ((dp + BitVec.ofNat 64 (4 * i)) ↦₃₂ BitVec.ofNat 32 ds[i]) ∗
      ((dp ↦ₛ B2.enc (ds.take i)) ∗ ((dp + BitVec.ofNat 64 (4 * i + 4)) ↦ₛ B2.enc (ds.drop (i + 1)))) :=
  Harness.Shake.Fpk16.enc_focus dp ds i h

theorem shamt_a (a : Nat) (ha : a < 32) :
    (BitVec.setWidth 32 (BitVec.zeroExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 a)) &&& 31#64)).toNat % 32
      = a := by
  have h31 : a &&& 31 = a % 32 := Nat.and_two_pow_sub_one_eq_mod a 5
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.zeroExtend_eq_setWidth]
  rw [Nat.mod_eq_of_lt (a := a) (by omega), Nat.mod_eq_of_lt (a := a) (by omega),
    Nat.mod_eq_of_lt (a := a) (by omega), show (31 : Nat) % 2 ^ 64 = 31 from rfl, h31]
  omega

theorem lsl_i (i a : Nat) (hi : i * 2 ^ a < 2 ^ 32) (ha : a < 32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 i) <<< a = BitVec.ofNat 32 (i * 2 ^ a) := by
  have hi' : i < 2 ^ 32 := by
    have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    calc i = i * 1 := by omega
      _ ≤ i * 2 ^ a := Nat.mul_le_mul_left _ this
      _ < _ := hi
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt hi]

/-- The FORS secret-key value of leaf `ti`. -/
abbrev skV (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (ti : Nat) : List (BitVec 8) :=
  Spec.shake256 (seed ++ (toSpec layer tree 6#32 kp 0#32 (BitVec.ofNat 32 ti)).bytes ++ sk) 16

theorem sf992 (sp : BitVec 64) :
    stackFrameAt sp 992 = (stackFrameAt sp 112 ∗ stackFrameAt (sp - 112#64) 880) := by
  have := stackFrameAt_split sp 112 880 (by omega)
  exact this

theorem sf_three (sp : BitVec 64) :
    (stackFrameAt sp 112 ∗ stackFrameAt (sp - 112#64) 880 ∗ stackFrameAt (sp - 992#64) (5616 - 992)) =
      stackFrameAt sp 5616 := by
  rw [sf_split sp 992 (by omega), sf992, sepConj_assoc]

/-- `call_thash16` with the caller's stack pointer named, so the frame stays small. -/
theorem call_thash16' (h : subroutine_ok Harness.Text.textProg 0x22b568#64 Thash16.thash16Spec)
    (s : State) (sp0 : BitVec 64) (hsp : s.sp = sp0) (out src a vp : BitVec 64) (seed : List (BitVec 8))
    (hseed : seed.length = 16)
    (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) (v : List (BitVec 8))
    (hv : v.length = 16)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b568#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = src) (hx2 : s.readReg64 (.gpr 2#5) = a)
    (hx3 : s.readReg64 (.gpr 3#5) = vp)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = sp0 → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ v) 16) ∗
         (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ (vp ↦ₛ v) ∗ Tables ∗
         Thash16.Tables2 ∗ rc ∗ stackFrameAt sp0 992 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 16 ∗ (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ (vp ↦ₛ v) ∗ Tables ∗
        Thash16.Tables2 ∗ rc ∗ stackFrameAt sp0 992 ∗ F) post := by
  subst hsp
  exact Harness.Shake.Xmss16.call_thash16 h s out src a vp seed hseed layer tree typ kp w2 w3 v hv F
    ret target post hpc hrun hal hlr hx0 hx1 hx2 hx3 hnext

theorem preA_eq (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 : SepProp) :
    (x1 ∗ x2 ∗ x3 ∗ x4 ∗ x5 ∗ x6 ∗ x7 ∗ x8 ∗ x9 ∗ x10 ∗ x11 ∗ x12 ∗ x13 ∗ x14 ∗ x15 ∗ x16 ∗ x17 ∗ x18) =
    (x3 ∗ x5 ∗ x9 ∗ x6 ∗ x13 ∗ x14 ∗ x15 ∗ (x4 ∗ x16) ∗ x1 ∗ x2 ∗ x7 ∗ x8 ∗ x10 ∗ x11 ∗ x12 ∗ x17 ∗ x18) := by
  ac_rfl

theorem postA_eq (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 : SepProp) :
    (x1 ∗ x2 ∗ x3 ∗ x4 ∗ x5 ∗ x6 ∗ x7 ∗ x8 ∗ x9 ∗ x10 ∗ x11 ∗ x12 ∗ x13 ∗ x14 ∗ x15 ∗ x16 ∗ x17 ∗ x18) =
    (x1 ∗ x2 ∗ x3 ∗ x5 ∗ x6 ∗ x7 ∗ x8 ∗ x9 ∗ (x10 ∗ (x11 ∗ x12)) ∗ x13 ∗ x14 ∗ x15 ∗
      (x4 ∗ x16 ∗ x17) ∗ x18) := by
  ac_rfl

theorem sw64_32 (n : Nat) (h : n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem sw64_32_64 (n : Nat) (h : n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
theorem skStep (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk)
    (hth : subroutine_ok Harness.Text.textProg 0x22b568#64 Thash16.thash16Spec)
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (dp ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8)) (ds : List Nat)
    (hv : VIo off0 cap data.length off ptr) (hfit : off0 + 4 * (data.length + 16) ≤ 0x1000000)
    (i a : Nat) (ha : 0 < a) (ha32 : a < 32) (hi : i < ds.length) (hds : ds[i] < 2 ^ a)
    (hI : (i + 1) * 2 ^ a ≤ 2 ^ 32) (hdl : ds.length < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ad60#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = dp)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 i)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 data.length)
    (hx23 : (s.readReg64 (.gpr 23#5)).truncate 32 = layer)
    (hx24 : s.readReg64 (.gpr 24#5) = ptr)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (hnext : ∀ (s' : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat),
      VIo off0 cap' (data.length + 16) off' ptr' →
      s'.pc = 0x22addc#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 19#5) = BitVec.ofNat 64 a →
      s'.readReg64 (.gpr 29#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 i →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 ds[i] →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (data.length + 16) →
      s'.readReg64 (.gpr 24#5) = ptr' →
      KeepRegsV [20#5, 23#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (VMo (s.sp + 416#64) off0 cap' ptr' off' (data ++ skV seed sk layer tree kp (ds[i] + i * 2 ^ a)) ∗
         ((s.sp + 432#64) ↦₆₄ BitVec.ofNat 64 (data.length + 16)) ∗
         ((s.sp + 376#64) ↦ₛ skV seed sk layer tree kp (ds[i] + i * 2 ^ a)) ∗
         ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 176#64) ↦ₛ sk) ∗
         ((s.sp + 168#64) ↦₆₄ tree) ∗ ((s.sp + 160#64) ↦₃₂ kp) ∗
         At (s.sp + 656#64) layer tree 6#32 kp 0#32 (BitVec.ofNat 32 (ds[i] + i * 2 ^ a)) ∗
         (dp ↦ₛ B2.enc ds) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 5616 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VMo (s.sp + 416#64) off0 cap ptr off data ∗
       ((s.sp + 432#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ memRegion (s.sp + 376#64) 16 ∗
       ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 176#64) ↦ₛ sk) ∗
       ((s.sp + 168#64) ↦₆₄ tree) ∗ ((s.sp + 160#64) ↦₃₂ kp) ∗
       Harness.Shake.Xmss16.Cells (s.sp + 656#64) o0 o1 o2 o3 o4 o5 ∗
       (dp ↦ₛ B2.enc ds) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 5616 ∗ F) post := by
  have hcode := sign16_hasCode
  rw [enc_focus' dp ds i hi, ← Harness.Shake.Fpk16.shl2 i (by omega)]
  simp only [Harness.Shake.Xmss16.Cells]
  have hsh : i * 2 ^ a < 2 ^ 32 := by
    have : i * 2 ^ a + 2 ^ a ≤ 2 ^ 32 := by rw [Nat.add_mul, Nat.one_mul] at hI; exact hI
    have : 0 < 2 ^ a := Nat.two_pow_pos a
    omega
  wp_sym_steps 3
  rw [shamt_a a ha32, lsl_i i a hsh ha32]
  have hti : ds[i] + i * 2 ^ a < 2 ^ 32 := by
    have : i * 2 ^ a + 2 ^ a ≤ 2 ^ 32 := by rw [Nat.add_mul, Nat.one_mul] at hI; exact hI
    omega
  wp_sym_steps 1
  rw [Harness.Shake.Fpk16.sw_ze, Harness.Shake.Fpk16.add32_val _ _ hti]
  wp_sym_steps 1
  rw [Harness.Shake.Fpk16.add_ult _ _ hti]
  simp only [Bool.false_eq_true, ite_false]
  wp_sym_steps 14
  simp only [Harness.Shake.Fpk16.tr64]
  rw [sf_split s.sp 992 (by omega)]
  refine sepWP_of_pre_eq ?_ (call_thash16' hth _ s.sp (by simp [wp_norm]) (s.sp + 376#64) (s.sp + 280#64)
    (s.sp + 656#64) (s.sp + 176#64) seed hseed layer tree 6#32 kp 0#32
    (BitVec.ofNat 32 (ds[i] + i * 2 ^ a)) sk hsk
    (VMo (s.sp + 416#64) off0 cap ptr off data ∗ ((s.sp + 432#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
     ((s.sp + 168#64) ↦₆₄ tree) ∗ ((s.sp + 160#64) ↦₃₂ kp) ∗
     ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 ds[i]) ∗ (dp ↦ₛ B2.enc (ds.take i)) ∗
     ((dp + BitVec.ofNat 64 (4 * i + 4)) ↦ₛ B2.enc (ds.drop (i + 1))) ∗
     stackFrameAt (s.sp - BitVec.ofNat 64 992) (5616 - 992) ∗ F)
    0x22adac#64 target post (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · rw [← Harness.Shake.Xmss16.cells_at]
    simp only [Harness.Shake.Xmss16.Cells, sepConj_assoc]
    ac_rfl
  intro sf hpcf hrunf half hspf hcsf
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcsf
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  rw [sf992]
  refine sepWP_of_pre_eq ?_ (pushA hdr hmc sf ptr off0 cap off data
    (skV seed sk layer tree kp (ds[i] + i * 2 ^ a)) (by simp [skV, Spec.shake256_length]) hv hfit
    (((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 176#64) ↦ₛ sk) ∗
     ((s.sp + 168#64) ↦₆₄ tree) ∗ ((s.sp + 160#64) ↦₃₂ kp) ∗
     At (s.sp + 656#64) layer tree 6#32 kp 0#32 (BitVec.ofNat 32 (ds[i] + i * 2 ^ a)) ∗
     ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 ds[i]) ∗ (dp ↦ₛ B2.enc (ds.take i)) ∗
     ((dp + BitVec.ofNat 64 (4 * i + 4)) ↦ₛ B2.enc (ds.drop (i + 1))) ∗
     Tables ∗ Thash16.Tables2 ∗ rc ∗
     stackFrameAt (s.sp - 112#64) 880 ∗ stackFrameAt (s.sp - 992#64) (5616 - 992) ∗ F)
    target post hpcf hrunf half (by rw [c22, hx22]) (by rw [c24, hx24]) ?_)
  · rw [hspf]; exact preA_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro s2 cap2 ptr2 off2 hv2 hpc2 hrun2 hal2 hsp2 h22 h24 hk
  have e26 : s2.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a := by
    rw [hk.1 26#5 (by decide), c26, hx26]
  have e3 : BitVec.ofNat 64 data.length + 16#64 = BitVec.ofNat 64 (data.length + 16) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_add]; omega
  have hdi : ds[i] < 2 ^ 32 := by omega
  rw [← hspf, ← hsp2]
  wp_sym_steps 4
  rw [e3, sw64_32_64 a (by omega)]
  refine sepWP_of_pre_eq ?_ (hnext _ cap2 ptr2 off2 hv2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [hsp2, hspf, enc_focus' dp ds i hi, Harness.Shake.Fpk16.shl2 i (by omega), ← sf_three]
    exact (postA_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  · simp [wp_norm]
  · simp [wp_norm, hrun2]
  · unfold State.spAligned at *; simpa [wp_norm] using hal2
  · simp [wp_norm, hsp2, hspf]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hk.1 20#5 (by decide), c20, hx20]
  · simp [wp_norm, hk.1 21#5 (by decide), c21, sw64_32 _ hdi]
  · simp [wp_norm]
  · simp [wp_norm, h24]
  · refine ⟨fun q hq => ?_, trivial, ?_⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with h | h | h | h | h | h <;> subst h <;>
        simp [wp_norm, hk.1 20#5 (by decide), hk.1 23#5 (by decide),
          hk.1 25#5 (by decide), hk.1 26#5 (by decide), hk.1 27#5 (by decide),
          hk.1 28#5 (by decide), c20, c23, c25, c26, c27, c28]
    · simp [wp_norm, hk.2.2, cv]

theorem skV_length (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (ti : Nat) : (skV seed sk layer tree kp ti).length = 16 := by
  simp [skV, Spec.shake256_length]

theorem treeL1 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : SepProp) :
    (x1 ∗ x2 ∗ x3 ∗ x4 ∗ x5 ∗ x6 ∗ x7 ∗ x8 ∗ x9 ∗ x10 ∗ x11 ∗ x12 ∗ x13 ∗ (x14 ∗ x15)) =
    (x8 ∗ (x1 ∗ x2 ∗ x3 ∗ x4 ∗ x5 ∗ x6 ∗ x7 ∗ x9 ∗ x10 ∗ x11 ∗ x12 ∗ x13 ∗ (x14 ∗ x15))) := by
  ac_rfl

theorem treeL2 (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 y16 y12 : SepProp) :
    ((y16 ∗ y12) ∗ (x1 ∗ x2 ∗ x3 ∗ x4 ∗ x5 ∗ x6 ∗ x7 ∗ x9 ∗ x10 ∗ x11 ∗ x12 ∗ x13 ∗ (x14 ∗ x15))) =
    (x1 ∗ x2 ∗ y16 ∗ x4 ∗ x5 ∗ x14 ∗ x10 ∗ x11 ∗ x12 ∗ x13 ∗ (x3 ∗ x6 ∗ x7 ∗ y12 ∗ x9 ∗ x15)) := by
  ac_rfl

theorem treeL3 (a1 a2 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 y16 y12 : SepProp) :
    (a1 ∗ a2 ∗ (y16 ∗ y12) ∗ a4 ∗ a5 ∗ a6 ∗ a7 ∗ a8 ∗ a9 ∗ a10 ∗ a11 ∗ a12 ∗ a13 ∗ a14 ∗ a15) =
    (a1 ∗ a2 ∗ y16 ∗ a4 ∗ a5 ∗ a6 ∗ a7 ∗ a8 ∗ a9 ∗ a10 ∗ a11 ∗ a12 ∗ a13 ∗ y12 ∗ a14 ∗ a15) := by
  ac_rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- One FORS tree, `0x22ad60` to `0x22ae40`: the secret-key leaf `ds[i]` of tree `i` and its
authentication path of `n + 1` siblings appended to the signature. -/
theorem treeStep (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk)
    (hth : subroutine_ok Harness.Text.textProg 0x22b568#64 Thash16.thash16Spec)
    (hfn : ∀ z, subroutine_ok Harness.Text.textProg 0x22b754#64 (Fors16.fors16Spec z))
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (ty kq w2 w3 : BitVec 32)
    (dp ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8)) (ds : List Nat)
    (hv : VIo off0 cap data.length off ptr)
    (i n : Nat) (hfit : off0 + 4 * (data.length + 16 + 16 * (n + 1)) ≤ 0x1000000)
    (ha32 : n + 1 < 32) (hi : i < ds.length) (hds : ds[i] < 2 ^ (n + 1))
    (hI : (i + 1) * 2 ^ (n + 1) ≤ 2 ^ 32) (hdl : ds.length < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ad60#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = dp)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 i)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 data.length)
    (hx23 : (s.readReg64 (.gpr 23#5)).truncate 32 = layer)
    (hx24 : s.readReg64 (.gpr 24#5) = ptr)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (n + 1))
    (hnext : ∀ (s' : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat),
      VIo off0 cap' (data.length + 16 + 16 * (n + 1)) off' ptr' →
      s'.pc = 0x22ae40#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (n + 1) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (data.length + 16 + 16 * (n + 1)) →
      s'.readReg64 (.gpr 24#5) = ptr' →
      KeepRegsV [20#5, 23#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (VMo (s.sp + 416#64) off0 cap' ptr' off'
            (data ++ skV seed sk layer tree kp (ds[i] + i * 2 ^ (n + 1)) ++
              authPathF seed sk layer tree ty kq i ds[i] 0 (n + 1)) ∗
         ((s.sp + 432#64) ↦₆₄ BitVec.ofNat 64 (data.length + 16 + 16 * (n + 1))) ∗
         (memRegion (s.sp + 656#64) 16 ∗ memRegion (s.sp + 656#64 + BitVec.ofNat 64 16) (28 - 16)) ∗
         ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 176#64) ↦ₛ sk) ∗
         At (s.sp + 448#64) layer tree ty kq w2 w3 ∗
         Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 5616 ∗
         (((s.sp + 376#64) ↦ₛ skV seed sk layer tree kp (ds[i] + i * 2 ^ (n + 1))) ∗
          ((s.sp + 168#64) ↦₆₄ tree) ∗ ((s.sp + 160#64) ↦₃₂ kp) ∗ (dp ↦ₛ B2.enc ds) ∗ F)) post) :
    SepWP Harness.Text.textProg target s
      (VMo (s.sp + 416#64) off0 cap ptr off data ∗
       ((s.sp + 432#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ memRegion (s.sp + 376#64) 16 ∗
       ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 176#64) ↦ₛ sk) ∗
       ((s.sp + 168#64) ↦₆₄ tree) ∗ ((s.sp + 160#64) ↦₃₂ kp) ∗
       Harness.Shake.Xmss16.Cells (s.sp + 656#64) o0 o1 o2 o3 o4 o5 ∗
       (dp ↦ₛ B2.enc ds) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 5616 ∗
       (At (s.sp + 448#64) layer tree ty kq w2 w3 ∗ F)) post := by
  refine skStep hdr hmc hth s seed sk hseed hsk layer tree kp o0 o1 o2 o3 o4 o5 dp ptr off0 cap off
    data ds hv (by omega) i (n + 1) (by omega) ha32 hi hds hI hdl
    (At (s.sp + 448#64) layer tree ty kq w2 w3 ∗ F) target post hpc hrun hal hx19 hx20 hx22 hx23
    hx24 hx26 ?_
  intro s1 cap1 ptr1 off1 hv1 hpc1 hrun1 hal1 hsp1 h19 h29 h20 h21 h22 h24 hk1
  have hA := authLoop hdr hmc hfn seed sk hseed hsk layer tree ty kq w2 w3 i ds[i]
    (((s.sp + 376#64) ↦ₛ skV seed sk layer tree kp (ds[i] + i * 2 ^ (n + 1))) ∗
     ((s.sp + 168#64) ↦₆₄ tree) ∗ ((s.sp + 160#64) ↦₃₂ kp) ∗
     memRegion (s.sp + 656#64 + BitVec.ofNat 64 16) (28 - 16) ∗ (dp ↦ₛ B2.enc ds) ∗ F)
    target post n 0 s1 ptr1 off0 cap1 off1 (data ++ skV seed sk layer tree kp (ds[i] + i * 2 ^ (n + 1)))
  simp only [List.length_append, skV_length, Nat.zero_add, hsp1] at hA
  refine SepWP.weaken_pre ?_ (hA hv1 hfit ha32 hds hI hpc1 hrun1 hal1 h19 h29 h20 h21 h22 ?_)
  · refine Entails.trans (Entails.of_eq (treeL1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
      (Entails.trans (sepConj_mono_left (Harness.Shake.Xmss16.at_mem _ _ _ _ _ _ _)) (Entails.of_eq ?_))
    rw [memRegion_split_le (s.sp + 656#64) 16 28 (by omega) (by omega)]
    exact treeL2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro s2 cap2 ptr2 off2 hv2 hpc2 hrun2 hal2 hsp2 h29' h22' h24' hk2
  refine sepWP_of_pre_eq ?_ (hnext s2 cap2 ptr2 off2 hv2 hpc2 hrun2 hal2 hsp2 h29' h22'
    h24' ⟨fun q hq => (hk2.1 q ?_).trans (hk1.1 q hq), trivial, hk2.2.2.trans hk1.2.2⟩)
  · exact treeL3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · simp only [KA, List.mem_cons, List.mem_nil_iff, or_false] at hq ⊢
    rcases hq with h | h | h | h | h | h <;> simp [h]

end Harness.Shake.Sign16
