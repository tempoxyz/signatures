/-
Discharges `Harness.MemOps.MemsetOk`, `Harness.MemOps.MemcpyOk`, and `Harness.MemOps.MemcmpOk`
directly on `Harness.Text.textProg` for the pinned `slhdsa-harness.elf`, with zero unproved
library hypotheses:
- `memset` (65 words at `0x234500`) via `VerifiedLibraries.Musl.Proofs.MemsetSym`;
- `memcpy` (99 words at `0x234370`) via `VerifiedLibraries.Musl.Proofs.MemcpySym`;
- `memcmp` (13 words at `0x234604`) proved directly over the musl 1.2.5 libc.a words.
-/
import Harness.Shake.VfyMemcmp
import VerifiedLibraries.Musl.Proofs.MemcpySym
import VerifiedLibraries.Musl.Proofs.MemsetSym
import ProofLib.SepLogic.WP.StepsProcess
import ProofLib.SepLogic.LoopTactics
import ProofLib.Placed.OpcodeExclusion
import ProofLib.GenPlacedFetches

namespace Harness.MemOpsProof
open Arm64 Arm64.Obj Arm64.Process Arm64.CType ProofLib ProofLib.StdStartup
  ProofLib.ProgramReflection ProofLib.GenPlacedFetches VerifiedLibraries.Musl
  Harness.Text Harness.MemOps

arm64_proof_prelude

/-! ## Word-slice checks against `Harness.Text.textProg` -/

private theorem textProg_externAt_none (pc : BitVec 64) : textProg.externAt? pc = none := by
  simp [textProg, Program.ofWords, Program.externAt?, Program.hookAtOff?]

private theorem textProg_hasWords_memcpy :
    textProg.hasWords 0x234370#64 memcpySymWords := by
  have h := textProg_hasWords 34148 99 memcpySymWords (by decide) (by decide +kernel)
  rwa [show textBase + BitVec.ofNat 64 (4 * 34148) = 0x234370#64 by decide] at h

private theorem textProg_hasWords_memset :
    textProg.hasWords 0x234500#64 memsetWordsSym := by
  have h := textProg_hasWords 34248 65 memsetWordsSym (by decide) (by decide +kernel)
  rwa [show textBase + BitVec.ofNat 64 (4 * 34248) = 0x234500#64 by decide] at h

def memcmpLibcaWords : List (BitVec 32) := [
  0xd1000421#32, 0xd2800003#32, 0xeb02007f#32, 0x54000100#32,
  0x38636804#32, 0x91000463#32, 0x38636825#32, 0x6b05009f#32,
  0x54ffff40#32, 0x4b050080#32, 0x14000002#32, 0x52800000#32,
  0xd65f03c0#32
]

private theorem textProg_hasWords_memcmp :
    textProg.hasWords 0x234604#64 memcmpLibcaWords := by
  have h := textProg_hasWords 34313 13 memcmpLibcaWords (by decide) (by decide +kernel)
  rwa [show textBase + BitVec.ofNat 64 (4 * 34313) = 0x234604#64 by decide] at h

/-! ## `memcpy` and `memset` lifting from pure-word programs -/

c_type_spec memcpySymSpec (dst src : ptr) (n : u64) (ghost bs : List (BitVec 8)) : ptr where
  c_arg dst : UninitSlot bs.length ⇝ MutSlice8 bs
  c_arg src : ShrRef ShrSlice8 bs
  c_arg n : Val (SliceLen bs)
  returns dst

private theorem memcpy_len_le {m : Memory} {dst src : BitVec 64}
    {bs : List (BitVec 8)} {R : SepProp} (hlen : bs.length ≤ 2 ^ 64)
    (h : m ⊨ memRegion dst bs.length ∗ memcpySrc false src bs ∗ R) :
    bs.length ≤ 2 ^ 63 := by
  have hro : m ⊨ (src ↦ᵣ bs) ∗ (memRegion dst bs.length ∗ R) := by
    dsimp only [memcpySrc, Bool.cond_false] at h
    refine Satisfies.pointsToBytes_to_ro ?_
    rwa [← sepConj_assoc, sepConj_comm (src ↦ₛ bs), sepConj_assoc]
  have hsep : ∀ a, InRegion src bs.length a → ¬InRegion dst bs.length a := fun a hs hd =>
    not_satisfies_ownsRO_ownsRW (ownsRO_pointsToBytesRO_at hlen hs)
      (ownsRW_sepConj_left (ownsRW_memRegion dst bs.length a hd)) hro
  have hself : ∀ b : BitVec 64, bs.length > 2 ^ 63 → InRegion b bs.length b := fun b hgt => by
    simp only [InRegion, BitVec.sub_self, BitVec.toNat_zero]; omega
  refine Classical.byContradiction fun hgt => ?_
  by_cases hsd : InRegion dst bs.length src
  · exact hsep src (hself src (by omega)) hsd
  · refine hsep dst ?_ (hself dst (by omega))
    simp only [InRegion] at hsd ⊢
    bv_omega

private theorem memcpy_codeAt_ok_sym (prog : Program) (a : BitVec 64)
    (hc : prog.hasWords a memcpySymWords) :
    subroutine_ok prog a memcpySymSpec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨dst, src, n, bs⟩ R s0 hpc hrun hpre -
  simp only [memcpySymSpec, CType.Bytes, CType.ShrSlice8, CType.MutSlice8, CType.SliceLen,
    CType.SemType.valWf, sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, -, hn⟩, hmem⟩ := hpre
  have hlen64 : bs.length ≤ 2 ^ 64 := hn ▸ Nat.le_of_lt n.isLt
  have hn63 := memcpy_len_le hlen64 (by simpa [memcpySrc] using hmem)
  refine ⟨memRegion dst bs.length ∗ memcpySrc false src bs, by simpa [memcpySrc, sepConj_assoc] using hmem, ?_⟩
  rw [memRegion_eq_exists_bytes dst bs.length hlen64, sepExists_sepConj_left]
  refine SepWP.exists_elim fun old => ?_
  rw [sepConj_assoc]
  refine SepWP.pure_elim fun hold => ?_
  refine SepWP.mono (memcpy_sepwp false prog a hc s0 dst src n old bs hpc hrun hx0 hx1 hx2
    (by omega) (by omega) (by omega)) ?_
  rintro sf P_f - - ⟨⟨hx0f, hspf, hcsf⟩, hent⟩
  refine ⟨fun hm => ?_, hspf, hcsf⟩
  simp only [memcpySymSpec, CType.Bytes, CType.MutSlice8, sepConj_assoc, satisfies_pure_sepConj]
  refine ⟨⟨trivial, hx0f⟩, ?_⟩
  rw [← sepConj_assoc]
  exact Satisfies.mono (sepConj_mono_left hent) hm

private theorem pureWordsProg_hasWords_of_base0 {words : List (BitVec 32)} (addr : BitVec 64)
    (hlen : 4 * words.length ≤ 2 ^ 64)
    (h0 : ((List.range words.length).all fun i =>
      (pureWordsProg 0#64 words).readWordOff (4 * i) == words[i]?) = true) :
    (pureWordsProg addr words).hasWords addr words :=
  pureWordsProg_hasWords hlen h0

private theorem pureWordsProg_allInstrs_of_base0 {words : List (BitVec 32)} (addr : BitVec 64)
    {f : Instr → Bool} (h0 : (pureWordsProg 0#64 words).allInstrs f = true) :
    (pureWordsProg addr words).allInstrs f = true :=
  h0

private theorem pureWordsProg_memset_hasWords (addr : BitVec 64) :
    (pureWordsProg addr memsetWordsSym).hasWords addr memsetWordsSym :=
  pureWordsProg_hasWords_of_base0 addr (by decide +kernel) (by decide +kernel)

private theorem pureWordsProg_memcpy_hasWords (addr : BitVec 64) :
    (pureWordsProg addr memcpySymWords).hasWords addr memcpySymWords :=
  pureWordsProg_hasWords_of_base0 addr (by decide +kernel) (by decide +kernel)

private theorem pureWordsProg_memset_allInstrs (addr : BitVec 64) :
    (pureWordsProg addr memsetWordsSym).allInstrs (fun i => !i.isSvc && !i.isMsrTpidrEl0) = true :=
  pureWordsProg_allInstrs_of_base0 addr (by decide +kernel)

private theorem pureWordsProg_memcpy_allInstrs (addr : BitVec 64) :
    (pureWordsProg addr memcpySymWords).allInstrs (fun i => !i.isSvc && !i.isMsrTpidrEl0) = true :=
  pureWordsProg_allInstrs_of_base0 addr (by decide +kernel)

/-! ## Discharging `MemsetOk` and `MemcpyOk` -/

theorem memset_ok : MemsetOk := by
  refine subroutine_ok_refine_entails
    (subroutine_ok_lift_pureWords_process
      (memset_codeAt_ok_sym _ 0x234500#64 (pureWordsProg_memset_hasWords 0x234500#64))
      (pureWordsProg_memset_allInstrs 0x234500#64) textProg_hasWords_memset textProg_externAt_none
      (h_pre_mem := fun _ _ _ => rfl) (h_post_mem := fun _ _ _ _ _ => rfl)) ?_
  rintro ⟨dst, b, len⟩ R s0 hpre
  simp only [stdMemsetSpec, sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, rfl, hx2, hlt⟩, hm⟩ := hpre
  have hlen : (BitVec.ofNat 64 len).toNat = len := by
    simp only [BitVec.toNat_ofNat]; omega
  refine ⟨(dst, s0.readReg32 .x1, BitVec.ofNat 64 len), ?_, fun sf => ?_⟩
  · simp only [memsetSymSpec, CType.MutSlice8, CType.Bytes, CType.U32, CType.SizeT,
      CType.scalarTy, CType.SemType.valWf, sepConj_assoc, satisfies_pure_sepConj, hlen]
    exact ⟨⟨hx0, trivial, hx2, trivial, trivial⟩, hm⟩
  · simp only [memsetSymSpec, stdMemsetSpec, CType.MutSlice8, CType.Bytes, hlen,
      pure_sepConj_pure_assoc]
    exact sepConj_mono_left (Entails.pure_mono fun h => ⟨h.2.2, h.1⟩)

theorem memcpy_ok : MemcpyOk := by
  refine subroutine_ok_refine_entails
    (subroutine_ok_lift_pureWords_process
      (memcpy_codeAt_ok_sym _ 0x234370#64 (pureWordsProg_memcpy_hasWords 0x234370#64))
      (pureWordsProg_memcpy_allInstrs 0x234370#64) textProg_hasWords_memcpy textProg_externAt_none
      (h_pre_mem := fun _ _ _ => rfl) (h_post_mem := fun _ _ _ _ _ => rfl)) ?_
  rintro ⟨dst, src, bs⟩ R s0 hpre
  simp only [stdMemcpySpec, sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hlt⟩, hm⟩ := hpre
  refine ⟨(dst, src, BitVec.ofNat 64 bs.length, bs), ?_, fun sf => ?_⟩
  · simp only [memcpySymSpec, CType.MutSlice8, CType.ShrSlice8, CType.Bytes, CType.SliceLen,
      CType.SemType.valWf, sepConj_assoc, satisfies_pure_sepConj, BitVec.toNat_ofNat]
    exact ⟨⟨hx0, hx1, hx2, trivial, Nat.mod_eq_of_lt hlt⟩, hm⟩
  · simp only [memcpySymSpec, stdMemcpySpec, CType.MutSlice8, CType.ShrSlice8, CType.Bytes,
      pure_sepConj_pure_assoc]
    exact sepConj_mono_left (Entails.pure_mono fun h => ⟨h.2.2, h.1⟩)

/-! ## Discharging `MemcmpOk` (13-word musl 1.2.5 `memcmp`) -/

private def memcmpBytes : List (BitVec 8) → List (BitVec 8) → BitVec 32
  | [], _ => 0#32
  | _, [] => 0#32
  | a :: as, b :: bs =>
    if a = b then memcmpBytes as bs else a.zeroExtend 32 - b.zeroExtend 32

private theorem memcmpBytes_eq_zero_iff : ∀ (xs ys : List (BitVec 8)),
    ys.length = xs.length → (memcmpBytes xs ys = 0#32 ↔ xs = ys)
  | [], [], _ => by simp [memcmpBytes]
  | a :: as, b :: bs, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    unfold memcmpBytes
    by_cases h : a = b
    · subst h; simp [memcmpBytes_eq_zero_iff as bs hlen]
    · simp only [h, ↓reduceIte, List.cons.injEq, false_and, iff_false]
      intro heq
      apply h
      have h1 : a.zeroExtend 32 = b.zeroExtend 32 := by bv_omega
      apply BitVec.eq_of_toNat_eq
      have h2 := congrArg BitVec.toNat h1
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide : 2^8 < 2^32)),
        Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2^8 < 2^32))] at h2
      exact h2

private theorem memcmp_drop_step {bs1 bs2 : List (BitVec 8)} {i : Nat}
    (h1 : i < bs1.length) (h2 : i < bs2.length) :
    memcmpBytes (bs1.drop i) (bs2.drop i) =
      if bs1.getD i 0#8 = bs2.getD i 0#8 then memcmpBytes (bs1.drop (i + 1)) (bs2.drop (i + 1))
      else (bs1.getD i 0#8).zeroExtend 32 - (bs2.getD i 0#8).zeroExtend 32 := by
  rw [List.drop_eq_getElem_cons h1, List.drop_eq_getElem_cons h2]
  simp only [memcmpBytes, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some]

theorem memcmp_ok : MemcmpOk := by
  have hc := textProg_hasWords_memcmp
  wp_init x s0
  rcases x with ⟨s1, s2, bs1, bs2⟩
  dsimp only [memcmpSpec] at *
  have hl2 : bs2.length = bs1.length := by assumption
  have hMlt : bs1.length < 2 ^ 64 := by assumption
  wp_step
  wp_step
  wp_loop_measure frame bs1.length (fun k st => k ≤ bs1.length ∧
    CalleeSavedPreserved s0 st ∧ st.sp = s0.sp ∧
    st.readReg64 .x0 = s1 ∧
    st.readReg64 .x1 = s2 - 1#64 ∧
    st.readReg64 .x2 = BitVec.ofNat 64 bs1.length ∧
    st.readReg64 .x3 = BitVec.ofNat 64 (bs1.length - k) ∧
    memcmpBytes (bs1.drop (bs1.length - k)) (bs2.drop (bs1.length - k)) = memcmpBytes bs1 bs2)
  case init => simp
  case base =>
    simp only [Nat.sub_zero] at *
    have hres : memcmpBytes (bs1.drop bs1.length) (bs2.drop bs1.length) = memcmpBytes bs1 bs2 := by
      assumption
    rw [List.drop_length, List.drop_eq_nil_of_le (by omega : bs2.length ≤ bs1.length)] at hres
    have h0 : memcmpBytes bs1 bs2 = 0#32 := by rw [← hres]; rfl
    have heq : bs1 = bs2 := (memcmpBytes_eq_zero_iff bs1 bs2 hl2).mp h0
    wp_sym_steps
    wp_done
  case step =>
    have hres : memcmpBytes (bs1.drop (bs1.length - (m' + 1))) (bs2.drop (bs1.length - (m' + 1))) =
        memcmpBytes bs1 bs2 := by assumption
    rw [memcmp_drop_step (by omega) (by omega)] at hres
    have hidx : bs1.length - (m' + 1) + 1 = bs1.length - m' := by omega
    have hne_end : BitVec.ofNat 64 (bs1.length - (m' + 1)) ≠ BitVec.ofNat 64 bs1.length := by
      intro heq
      have h1 : (BitVec.ofNat 64 (bs1.length - (m' + 1))).toNat =
          (BitVec.ofNat 64 bs1.length).toNat := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hMlt] at h1
      omega
    have hx3' : BitVec.ofNat 64 (bs1.length - (m' + 1)) + 1#64 =
        BitVec.ofNat 64 (bs1.length - m') := by
      rw [← hidx]; bv_omega
    have hea2 : (s2 - 1#64) + BitVec.ofNat 64 (bs1.length - m') =
        s2 + BitVec.ofNat 64 (bs1.length - (m' + 1)) := by
      rw [← hidx]; bv_omega
    by_cases heq : bs1.getD (bs1.length - (m' + 1)) 0#8 = bs2.getD (bs1.length - (m' + 1)) 0#8
    · right
      simp only [heq, ↓reduceIte, hidx] at hres
      wp_sym_steps
      wp_done
    · left
      simp only [heq, ↓reduceIte] at hres
      have hne : bs1 ≠ bs2 := by
        intro h
        subst h
        exact heq rfl
      have hsub_ne : (bs1.getD (bs1.length - (m' + 1)) 0#8).zeroExtend 32 -
          (bs2.getD (bs1.length - (m' + 1)) 0#8).zeroExtend 32 ≠ 0#32 := by
        rw [hres]
        exact mt (memcmpBytes_eq_zero_iff bs1 bs2 hl2).mp hne
      have hiff : (memcmpBytes bs1 bs2 = 0#32 ↔ False) :=
        iff_false_intro (mt (memcmpBytes_eq_zero_iff bs1 bs2 hl2).mp hne)
      wp_sym_steps
      wp_done

end Harness.MemOpsProof
