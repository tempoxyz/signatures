import MlDsaExtracted.Funs
import MlDsaExtracted.DecodeSpec
import VCVio.Algorithms.Keccak

/-!
# Extracted Keccak-f[1600] and SHAKE128/SHAKE256 Refinement Against VCVio

Proves over the Aeneas-extracted Rust MIR (`keccak_backend = "soft"`):
1. `keccak_p_inline_refines_vcvio`: `keccak.backends.soft.keccak_p_inline` (and `keccak_p`)
   never panics on any 25-lane state and produces the exact 25 lanes of
   `VCVio.Algorithms.Keccak.f1600`.
-/

open Aeneas Aeneas.Std Result ControlFlow
open ml_dsa_extract_harness
open MlDsaExtracted.DecodeSpec

namespace MlDsaExtracted.ShakeSpec

/-! ## Conversion between Aeneas `Array Std.U64 25#usize` and VCVio `_root_.Array UInt64` -/

def u64ToVcvio (w : Std.U64) : UInt64 := UInt64.ofBitVec w.bv

def stateToVcvio (st : Array Std.U64 25#usize) : _root_.Array UInt64 :=
  (st.val.map u64ToVcvio).toArray

private theorem stateToVcvio_size (st : Array Std.U64 25#usize) :
    (stateToVcvio st).size = 25 := by
  simp [stateToVcvio, st.property]

private theorem stateToVcvio_getElem! (st : Array Std.U64 25#usize) (i : ℕ) (hi : i < 25) :
    (stateToVcvio st)[i]! = u64ToVcvio (st.val[i]'(by rw [st.property]; exact hi)) := by
  have hsz : i < (stateToVcvio st).size := by rw [stateToVcvio_size]; exact hi
  rw [getElem!_pos (stateToVcvio st) i hsz]
  simp [stateToVcvio]

private theorem u64ToVcvio_xor (a b : Std.U64) :
    u64ToVcvio (a ^^^ b) = u64ToVcvio a ^^^ u64ToVcvio b := by
  apply UInt64.eq_of_toBitVec_eq; rfl

private theorem u64ToVcvio_and (a b : Std.U64) :
    u64ToVcvio (a &&& b) = u64ToVcvio a &&& u64ToVcvio b := by
  apply UInt64.eq_of_toBitVec_eq; rfl

private theorem u64ToVcvio_not (a : Std.U64) :
    u64ToVcvio (~~~a) = ~~~(u64ToVcvio a) := by
  apply UInt64.eq_of_toBitVec_eq; rfl

private theorem u64ToVcvio_rotl (a : Std.U64) (n : ℕ) (hn0 : 0 < n) (hn : n < 64) :
    u64ToVcvio ⟨a.bv.rotateLeft n⟩ = VCVio.Algorithms.Keccak.rotl64 (u64ToVcvio a) n := by
  apply UInt64.eq_of_toBitVec_eq
  unfold u64ToVcvio VCVio.Algorithms.Keccak.rotl64
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight]
  have hn_mod : (n.toUInt64.toBitVec % 64).toNat = n := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt hn]
  have h64n_mod : ((64 - n).toUInt64.toBitVec % 64).toNat = 64 - n := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt (show 64 - n < 64 by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (a.bv.rotateLeft n).getLsbD i =
    ((a.bv <<< (n.toUInt64.toBitVec % 64).toNat) |||
     (a.bv >>> ((64 - n).toUInt64.toBitVec % 64).toNat)).getLsbD i
  rw [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, hn_mod, h64n_mod, Nat.mod_eq_of_lt hn]
  by_cases h : i < n
  · simp [h]
  · have hge : 64 ≤ 64 - n + i := by omega
    have hfalse : a.bv.getLsbD (64 - n + i) = false := by
      simp only [BitVec.getLsbD]
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le a.bv.isLt (Nat.pow_le_pow_right (by decide) hge))
    simp [h, hi, hfalse]

/-! ## Local Aeneas loop / scalar helpers -/

private theorem loop_step_done {α β : Type} {f : α → Result (ControlFlow α β)} {a : α} {b : β}
    (h : f a = ok (done b)) : loop f a = ok b := by
  rw [loop.eq_1, h, bind_ok]

private theorem loop_step_cont {α β : Type} {f : α → Result (ControlFlow α β)} {a a' : α} {b : β}
    (h : f a = ok (cont a')) (h2 : loop f a' = ok b) : loop f a = ok b := by
  rw [loop.eq_1, h, bind_ok]; exact h2

private theorem array_index_ok {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Array.index_usize a i = ok (a.val[i.val]'(by rw [a.property]; exact hi)) := by
  unfold Array.index_usize
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  change (match a.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) = ok _
  rw [List.getElem?_eq_getElem hlt]

private theorem array_index_mut_ok {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Array.index_mut_usize a i =
      ok (a.val[i.val]'(by rw [a.property]; exact hi), fun v => Std.Array.set a i v) := by
  unfold Array.index_mut_usize
  apply bind_step (array_index_ok a i hi); rfl

private theorem usize_add_ok (a b : Std.Usize) (h : a.val + b.val ≤ Std.Usize.max) :
    ∃ c : Std.Usize, (a + b : Result Std.Usize) = ok c ∧ c.val = a.val + b.val := by
  change ∃ c, UScalar.add a b = ok c ∧ c.val = a.val + b.val
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt ofOption UScalar.check_bounds
  have hcb : decide (a.val + b.val < 2 ^ UScalarTy.Usize.numBits) = true := by
    simp only [decide_eq_true_eq]; scalar_tac
  rw [dite_eq_left hcb]
  exact ⟨_, rfl, by simp [UScalar.ofNatCore_val_eq]⟩

private theorem usize_mul_ok (a b : Std.Usize) (h : a.val * b.val ≤ Std.Usize.max) :
    ∃ c : Std.Usize, (a * b : Result Std.Usize) = ok c ∧ c.val = a.val * b.val := by
  change ∃ c, UScalar.mul a b = ok c ∧ c.val = a.val * b.val
  unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt ofOption UScalar.check_bounds
  have hcb : decide (a.val * b.val < 2 ^ UScalarTy.Usize.numBits) = true := by
    simp only [decide_eq_true_eq]; scalar_tac
  rw [dite_eq_left hcb]
  exact ⟨_, rfl, by simp [UScalar.ofNatCore_val_eq]⟩

private theorem usize_rem_ok (a b : Std.Usize) (hb : b.val ≠ 0) :
    ∃ c : Std.Usize, (a % b : Result Std.Usize) = ok c ∧ c.val = a.val % b.val := by
  change ∃ c, UScalar.rem a b = ok c ∧ c.val = a.val % b.val
  unfold UScalar.rem
  split_ifs with hz
  · refine ⟨_, rfl, ?_⟩
    change (a.bv % b.bv).toNat = a.bv.toNat % b.bv.toNat
    exact BitVec.toNat_umod
  · exfalso; apply hz; simp only [bne_iff_ne, ne_eq]; intro hbv
    exact hb (by change b.bv.toNat = 0; simp [hbv])

private theorem range_next_lt (s e : Std.Usize) (h : s.val < e.val) :
    ∃ s1 : Std.Usize,
      Aeneas.Std.Mono.range_next_usize { start := s, «end» := e } =
        ok (some s, { start := s1, «end» := e }) ∧
      s1.val = s.val + 1 := by
  have hlt : s < e := h
  obtain ⟨s1, hs1_eq, hs1_val⟩ := usize_add_ok s 1#usize (by have := e.hBounds; scalar_tac)
  refine ⟨s1, ?_, by simpa using hs1_val⟩
  unfold Aeneas.Std.Mono.range_next_usize
  simp only [hlt, ↓reduceIte, hs1_eq, bind_ok]

private theorem range_next_ge (s e : Std.Usize) (h : ¬ s.val < e.val) :
    Aeneas.Std.Mono.range_next_usize { start := s, «end» := e } =
      ok (none, { start := s, «end» := e }) := by
  have hlt : ¬ (s < e) := h
  unfold Aeneas.Std.Mono.range_next_usize
  simp only [hlt, ↓reduceIte]

/-! ## Part 1: Round constants `RC` -/

private theorem rc_spec :
    U64.Insts.KeccakBackendsSoftLaneSize.RC = ok (Array.to_slice keccak.consts.RC) := by
  have hloop : ∀ (rem : ℕ) (i : Std.Usize), rem = 24 - i.val → (hle : i.val ≤ 24) →
      ∀ (acc : Array Std.U64 24#usize),
      (∀ k (hk : k < i.val), acc.val[k]'(by rw [acc.property]; simp; omega) =
        keccak.consts.RC.val[k]'(by rw [keccak.consts.RC.property]; simp; omega)) →
      U64.Insts.KeccakBackendsSoftLaneSize.RC_loop acc i = ok keccak.consts.RC := by
    intro rem
    induction rem with
    | zero =>
      intro i hrem hle acc hacc
      have hi24 : i.val = 24 := by omega
      unfold U64.Insts.KeccakBackendsSoftLaneSize.RC_loop
      apply loop_step_done
      dsimp only
      unfold U64.Insts.KeccakBackendsSoftLaneSize.RC_loop.body
      have hlen : (Slice.len (Array.to_slice acc)).val = 24 := by
        simp [Slice.len, Array.to_slice, Slice.from_val, acc.property]
      have hnot : ¬ (i < Slice.len (Array.to_slice acc)) := by
        change ¬ (i.val < (Slice.len (Array.to_slice acc)).val); omega
      simp only [lift, bind_ok, hnot, ↓reduceIte]
      congr 1; congr 1
      have hlist : acc.val = keccak.consts.RC.val :=
        List.ext_getElem (by rw [acc.property, keccak.consts.RC.property])
          (fun k hk1 _ => hacc k (by rw [acc.property] at hk1; simp at hk1; omega))
      exact Std.Array.ext acc keccak.consts.RC hlist
    | succ r ih =>
      intro i hrem hle acc hacc
      have hilt : i.val < 24 := by omega
      have hlen : (Slice.len (Array.to_slice acc)).val = 24 := by
        simp [Slice.len, Array.to_slice, Slice.from_val, acc.property]
      have hlt : i < Slice.len (Array.to_slice acc) := by
        change i.val < (Slice.len (Array.to_slice acc)).val; omega
      have hidx_rc := array_index_ok keccak.consts.RC i (by simp; omega)
      have hmut := array_index_mut_ok acc i (by simp; omega)
      obtain ⟨i1, hi1_eq, hi1_val⟩ := usize_add_ok i 1#usize (by have := i.hBounds; scalar_tac)
      have hi1_val' : i1.val = i.val + 1 := by simpa using hi1_val
      let acc1 := Std.Array.set acc i (keccak.consts.RC.val[i.val]'(by rw [keccak.consts.RC.property]; simp; omega))
      unfold U64.Insts.KeccakBackendsSoftLaneSize.RC_loop
      apply loop_step_cont (a' := (acc1, i1))
      · dsimp only
        unfold U64.Insts.KeccakBackendsSoftLaneSize.RC_loop.body
        simp only [lift, bind_ok, hlt, ↓reduceIte, hidx_rc, hmut, hi1_eq]; rfl
      · apply ih i1 (by omega) (by omega) acc1
        intro k hk
        simp only [acc1, Std.Array.set, Array.from_val]
        by_cases hki : k = i.val
        · subst hki; simp [List.getElem_set_self]
        · rw [List.getElem_set_ne (by omega : i.val ≠ k)]
          exact hacc k (by omega)
  unfold U64.Insts.KeccakBackendsSoftLaneSize.RC
  dsimp only
  rw [hloop 24 0#usize rfl (by decide) (Array.repeat 24#usize 0#u64) (fun _ hk => by simp at hk), bind_ok]

private theorem rc_matches_vcvio (r : ℕ) (hr : r < 24) :
    u64ToVcvio (keccak.consts.RC.val[r]'(by rw [keccak.consts.RC.property]; simp; omega)) =
      VCVio.Algorithms.Keccak.roundConstants[r]! := by
  have h : ∀ k : Fin 24,
      u64ToVcvio (keccak.consts.RC.val[k.val]'(by rw [keccak.consts.RC.property]; exact k.isLt)) =
      VCVio.Algorithms.Keccak.roundConstants[k.val]! := by
    unfold keccak.consts.RC
    decide
  exact h ⟨r, hr⟩

/-! ## Part 2: Theta parity (`loop0_loop0`) -/

private def thetaC (st : Array Std.U64 25#usize) (x : ℕ) (hx : x < 5) : Std.U64 :=
  (st.val[x]'(by rw [st.property]; simp; omega)) ^^^
  (st.val[x + 5]'(by rw [st.property]; simp; omega)) ^^^
  (st.val[x + 10]'(by rw [st.property]; simp; omega)) ^^^
  (st.val[x + 15]'(by rw [st.property]; simp; omega)) ^^^
  (st.val[x + 20]'(by rw [st.property]; simp; omega))

private theorem theta_c_inner_spec (st : Array Std.U64 25#usize)
    (arr : Array Std.U64 5#usize) (x : Std.Usize) (hx : x.val < 5)
    (hzero : arr.val[x.val]'(by rw [arr.property]; simp; omega) = 0#u64) :
    ∃ arr1 : Array Std.U64 5#usize,
      keccak.backends.soft.keccak_p_inline_loop0_loop0_loop0
        { start := 0#usize, «end» := 5#usize } st arr x = ok arr1 ∧
      ∀ k (hk : k < 5),
        arr1.val[k]'(by rw [arr1.property]; simp; omega) =
          if k = x.val then thetaC st x.val hx
          else arr.val[k]'(by rw [arr.property]; simp; omega) := by
  have hstep : ∀ (y : Std.Usize) (hy : y.val < 5) (a : Array Std.U64 5#usize),
      ∃ y1 : Std.Usize,
        y1.val = y.val + 1 ∧
        keccak.backends.soft.keccak_p_inline_loop0_loop0_loop0.body st x
          { start := y, «end» := 5#usize } a =
        ok (cont ({ start := y1, «end» := 5#usize },
          Std.Array.set a x ((a.val[x.val]'(by rw [a.property]; simp; omega)) ^^^
            (st.val[5 * y.val + x.val]'(by rw [st.property]; simp; omega))))) := by
    intro y hy a
    obtain ⟨y1, hnext, hy1⟩ := range_next_lt y 5#usize (by simp; omega)
    have hmut := array_index_mut_ok a x (by simp; omega)
    obtain ⟨i1, hi1_eq, hi1_val⟩ := usize_mul_ok 5#usize y (by have := y.hBounds; scalar_tac)
    have hi1_val' : i1.val = 5 * y.val := by simpa using hi1_val
    obtain ⟨i2, hi2_eq, hi2_val⟩ := usize_add_ok i1 x (by have := y.hBounds; scalar_tac)
    have hi2_val' : i2.val = 5 * y.val + x.val := by omega
    have hst := array_index_ok st i2 (by simp; omega)
    refine ⟨y1, hy1, ?_⟩
    unfold keccak.backends.soft.keccak_p_inline_loop0_loop0_loop0.body
    apply bind_step hnext
    change (do
      let (i, back) ← Array.index_mut_usize a x
      let i1 ← 5#usize * y
      let i2 ← i1 + x
      let i3 ← Array.index_usize st i2
      let i4 ← U64.Insts.CoreOpsBitBitXorAssignU64.bitxor_assign i i3
      ok (cont (({ start := y1, «end» := 5#usize } : core.ops.range.Range Std.Usize), back i4))) = _
    simp only [hmut, bind_tc_ok, hi1_eq, hi2_eq, hst, U64.Insts.CoreOpsBitBitXorAssignU64.bitxor_assign, hi2_val']
  obtain ⟨y1, hy1, hs0⟩ := hstep 0#usize (by decide) arr
  have hy1e : y1 = 1#usize := by apply UScalar.eq_of_val_eq; simpa using hy1
  subst hy1e
  set a1 := Std.Array.set arr x ((arr.val[x.val]'(by rw [arr.property]; simp; omega)) ^^^ (st.val[x.val]'(by rw [st.property]; simp; omega)))
  obtain ⟨y2, hy2, hs1⟩ := hstep 1#usize (by decide) a1
  have hy2e : y2 = 2#usize := by apply UScalar.eq_of_val_eq; simpa using hy2
  subst hy2e
  set a2 := Std.Array.set a1 x ((a1.val[x.val]'(by rw [a1.property]; simp; omega)) ^^^ (st.val[5 + x.val]'(by rw [st.property]; simp; omega)))
  obtain ⟨y3, hy3, hs2⟩ := hstep 2#usize (by decide) a2
  have hy3e : y3 = 3#usize := by apply UScalar.eq_of_val_eq; simpa using hy3
  subst hy3e
  set a3 := Std.Array.set a2 x ((a2.val[x.val]'(by rw [a2.property]; simp; omega)) ^^^ (st.val[10 + x.val]'(by rw [st.property]; simp; omega)))
  obtain ⟨y4, hy4, hs3⟩ := hstep 3#usize (by decide) a3
  have hy4e : y4 = 4#usize := by apply UScalar.eq_of_val_eq; simpa using hy4
  subst hy4e
  set a4 := Std.Array.set a3 x ((a3.val[x.val]'(by rw [a3.property]; simp; omega)) ^^^ (st.val[15 + x.val]'(by rw [st.property]; simp; omega)))
  obtain ⟨y5, hy5, hs4⟩ := hstep 4#usize (by decide) a4
  have hy5e : y5 = 5#usize := by apply UScalar.eq_of_val_eq; simpa using hy5
  subst hy5e
  set a5 := Std.Array.set a4 x ((a4.val[x.val]'(by rw [a4.property]; simp; omega)) ^^^ (st.val[20 + x.val]'(by rw [st.property]; simp; omega)))
  refine ⟨a5, ?_, ?_⟩
  · unfold keccak.backends.soft.keccak_p_inline_loop0_loop0_loop0
    apply loop_step_cont (a' := ({ start := 1#usize, «end» := 5#usize }, a1))
    · dsimp only; simpa [a1] using hs0
    · apply loop_step_cont (a' := ({ start := 2#usize, «end» := 5#usize }, a2))
      · dsimp only; simpa [a2] using hs1
      · apply loop_step_cont (a' := ({ start := 3#usize, «end» := 5#usize }, a3))
        · dsimp only; simpa [a3] using hs2
        · apply loop_step_cont (a' := ({ start := 4#usize, «end» := 5#usize }, a4))
          · dsimp only; simpa [a4] using hs3
          · apply loop_step_cont (a' := ({ start := 5#usize, «end» := 5#usize }, a5))
            · dsimp only; simpa [a5] using hs4
            · apply loop_step_done
              dsimp only
              unfold keccak.backends.soft.keccak_p_inline_loop0_loop0_loop0.body
              rw [range_next_ge 5#usize 5#usize (by decide), bind_ok]; rfl
  · intro k hk
    by_cases hkx : k = x.val
    · subst hkx
      rw [ite_eq_left rfl]
      have h0x : (0#u64 : Std.U64) ^^^ (st.val[x.val]'(by rw [st.property]; simp; omega)) =
          st.val[x.val]'(by rw [st.property]; simp; omega) := by
        apply UScalar.eq_of_val_eq; change (0#64 ^^^ _).toNat = _; simp
      simp only [a5, a4, a3, a2, a1, Std.Array.set, Array.from_val, List.getElem_set_self, hzero, h0x, thetaC]
      have h1 : x.val + 5 = 5 + x.val := by omega
      have h2 : x.val + 10 = 10 + x.val := by omega
      have h3 : x.val + 15 = 15 + x.val := by omega
      have h4 : x.val + 20 = 20 + x.val := by omega
      simp only [h1, h2, h3, h4]
    · rw [ite_eq_right hkx]
      simp only [a5, a4, a3, a2, a1, Std.Array.set, Array.from_val]
      rw [List.getElem_set_ne (by omega : x.val ≠ k), List.getElem_set_ne (by omega : x.val ≠ k),
          List.getElem_set_ne (by omega : x.val ≠ k), List.getElem_set_ne (by omega : x.val ≠ k),
          List.getElem_set_ne (by omega : x.val ≠ k)]

private theorem theta_c_spec (st : Array Std.U64 25#usize) :
    ∃ arr1 : Array Std.U64 5#usize,
      keccak.backends.soft.keccak_p_inline_loop0_loop0
        { start := 0#usize, «end» := 5#usize }
        { start := 0#usize, «end» := 5#usize }
        st (Array.repeat 5#usize 0#u64) = ok arr1 ∧
      ∀ x (hx : x < 5), arr1.val[x]'(by rw [arr1.property]; simp; omega) = thetaC st x hx := by
  have hloop : ∀ (rem : ℕ) (start : Std.Usize), rem = 5 - start.val → start.val ≤ 5 →
      ∀ (acc : Array Std.U64 5#usize),
      (∀ k (hk : k < 5), start.val ≤ k → acc.val[k]'(by rw [acc.property]; simp; omega) = 0#u64) →
      ∃ out : Array Std.U64 5#usize,
        keccak.backends.soft.keccak_p_inline_loop0_loop0
          { start := 0#usize, «end» := 5#usize } { start := start, «end» := 5#usize } st acc = ok out ∧
        ∀ k (hk : k < 5),
          out.val[k]'(by rw [out.property]; simp; omega) =
            if start.val ≤ k then thetaC st k hk else acc.val[k]'(by rw [acc.property]; simp; omega) := by
    intro rem
    induction rem with
    | zero =>
      intro start hrem hle acc _
      refine ⟨acc, ?_, ?_⟩
      · unfold keccak.backends.soft.keccak_p_inline_loop0_loop0
        apply loop_step_done
        dsimp only; unfold keccak.backends.soft.keccak_p_inline_loop0_loop0.body
        rw [range_next_ge start 5#usize (by simp; omega), bind_ok]; rfl
      · intro k hk; rw [ite_eq_right (by omega)]
    | succ r ih =>
      intro start hrem hle acc hzero
      have hs : start.val < 5 := by omega
      obtain ⟨start1, hnext, hs1⟩ := range_next_lt start 5#usize (by simp; omega)
      obtain ⟨acc1, hinner, hacc1⟩ := theta_c_inner_spec st acc start hs (hzero start.val hs (le_refl _))
      obtain ⟨out, hloop', hout⟩ := ih start1 (by omega) (by omega) acc1 (fun k hk hge => by
        rw [hacc1 k hk, ite_eq_right (by omega)]; exact hzero k hk (by omega))
      refine ⟨out, ?_, ?_⟩
      · unfold keccak.backends.soft.keccak_p_inline_loop0_loop0
        apply loop_step_cont (a' := ({ start := start1, «end» := 5#usize }, acc1))
        · dsimp only; unfold keccak.backends.soft.keccak_p_inline_loop0_loop0.body
          apply bind_step hnext
          change (do
            let array1 ← keccak.backends.soft.keccak_p_inline_loop0_loop0_loop0
              { start := 0#usize, «end» := 5#usize } st acc start
            ok (cont (({ start := start1, «end» := 5#usize } : core.ops.range.Range Std.Usize), array1))) = _
          simp only [hinner, bind_tc_ok]
        · exact hloop'
      · intro k hk
        rw [hout k hk]
        by_cases hge : start.val ≤ k
        · rw [ite_eq_left hge]
          by_cases hgt : start1.val ≤ k
          · rw [ite_eq_left hgt]
          · have hkeq : k = start.val := by omega
            subst hkeq
            rw [ite_eq_right hgt, hacc1 start.val hs, ite_eq_left rfl]
        · rw [ite_eq_right hge, ite_eq_right (by omega), hacc1 k hk, ite_eq_right (by omega)]
  obtain ⟨out, hok, hspec⟩ := hloop 5 0#usize rfl (by decide) (Array.repeat 5#usize 0#u64) (fun k hk _ => by
    simp only [Array.repeat, Array.from_val]; interval_cases k <;> rfl)
  refine ⟨out, hok, fun x hx => ?_⟩
  simpa using hspec x hx

/-! ## Part 3: Theta apply (`loop0_loop1`) -/

private def thetaD (c : Array Std.U64 5#usize) (x : ℕ) : Std.U64 :=
  (c.val[(x + 4) % 5]'(by rw [c.property]; simp; omega)) ^^^
  ⟨(c.val[(x + 1) % 5]'(by rw [c.property]; simp; omega)).bv.rotateLeft 1⟩

private theorem theta_apply_inner_spec (x : Std.Usize) (hx : x.val < 5) (t1 t2 : Std.U64)
    (st : Array Std.U64 25#usize) :
    ∃ st1 : Array Std.U64 25#usize,
      keccak.backends.soft.keccak_p_inline_loop0_loop1_loop0
        { start := 0#usize, «end» := 5#usize } st x t1 t2 = ok st1 ∧
      ∀ idx (hidx : idx < 25),
        st1.val[idx]'(by rw [st1.property]; simp; omega) =
          if idx % 5 = x.val then (st.val[idx]'(by rw [st.property]; simp; omega)) ^^^ (t1 ^^^ t2)
          else st.val[idx]'(by rw [st.property]; simp; omega) := by
  have hloop : ∀ (rem : ℕ) (start : Std.Usize), rem = 5 - start.val → start.val ≤ 5 →
      ∀ (acc : Array Std.U64 25#usize),
      ∃ out : Array Std.U64 25#usize,
        keccak.backends.soft.keccak_p_inline_loop0_loop1_loop0
          { start := start, «end» := 5#usize } acc x t1 t2 = ok out ∧
        ∀ idx (hidx : idx < 25),
          out.val[idx]'(by rw [out.property]; simp; omega) =
            if idx % 5 = x.val ∧ start.val ≤ idx / 5 then
              (acc.val[idx]'(by rw [acc.property]; simp; omega)) ^^^ (t1 ^^^ t2)
            else acc.val[idx]'(by rw [acc.property]; simp; omega) := by
    intro rem
    induction rem with
    | zero =>
      intro start hrem hle acc
      refine ⟨acc, ?_, ?_⟩
      · unfold keccak.backends.soft.keccak_p_inline_loop0_loop1_loop0
        apply loop_step_done
        dsimp only; unfold keccak.backends.soft.keccak_p_inline_loop0_loop1_loop0.body
        rw [range_next_ge start 5#usize (by simp; omega), bind_ok]; rfl
      · intro idx hidx; rw [ite_eq_right (by omega)]
    | succ r ih =>
      intro start hrem hle acc
      have hs : start.val < 5 := by omega
      obtain ⟨start1, hnext, hs1⟩ := range_next_lt start 5#usize (by simp; omega)
      obtain ⟨i, hi_eq, hi_val⟩ := usize_mul_ok 5#usize start (by have := start.hBounds; scalar_tac)
      have hi_val' : i.val = 5 * start.val := by simpa using hi_val
      obtain ⟨i1, hi1_eq, hi1_val⟩ := usize_add_ok i x (by have := start.hBounds; scalar_tac)
      have hi1_val' : i1.val = 5 * start.val + x.val := by omega
      have hmut := array_index_mut_ok acc i1 (by simp; omega)
      let acc1 := Std.Array.set acc i1 ((acc.val[i1.val]'(by rw [acc.property]; simp; omega)) ^^^ (t1 ^^^ t2))
      obtain ⟨out, hloop', hout⟩ := ih start1 (by omega) (by omega) acc1
      refine ⟨out, ?_, ?_⟩
      · unfold keccak.backends.soft.keccak_p_inline_loop0_loop1_loop0
        apply loop_step_cont (a' := ({ start := start1, «end» := 5#usize }, acc1))
        · dsimp only; unfold keccak.backends.soft.keccak_p_inline_loop0_loop1_loop0.body
          apply bind_step hnext
          change (do
            let i ← 5#usize * start
            let i1 ← i + x
            let (i2, back) ← Array.index_mut_usize acc i1
            let i3 ← U64.Insts.CoreOpsBitBitXorU64.bitxor t1 t2
            let i4 ← U64.Insts.CoreOpsBitBitXorAssignU64.bitxor_assign i2 i3
            ok (cont (({ start := start1, «end» := 5#usize } : core.ops.range.Range Std.Usize), back i4))) = _
          simp only [hi_eq, bind_tc_ok, hi1_eq, hmut, U64.Insts.CoreOpsBitBitXorU64.bitxor,
            U64.Insts.CoreOpsBitBitXorAssignU64.bitxor_assign]
          rfl
        · exact hloop'
      · intro idx hidx
        rw [hout idx hidx]
        by_cases hcond : idx % 5 = x.val ∧ start.val ≤ idx / 5
        · rw [ite_eq_left hcond]
          by_cases hgt : idx % 5 = x.val ∧ start1.val ≤ idx / 5
          · rw [ite_eq_left hgt]
            simp only [acc1, Std.Array.set, Array.from_val]
            rw [List.getElem_set_ne (by omega : i1.val ≠ idx)]
          · rw [ite_eq_right hgt]
            have heq : idx = i1.val := by omega
            subst heq
            simp only [acc1, Std.Array.set, Array.from_val, List.getElem_set_self]
        · rw [ite_eq_right hcond, ite_eq_right (by omega)]
          simp only [acc1, Std.Array.set, Array.from_val]
          rw [List.getElem_set_ne (by omega : i1.val ≠ idx)]
  obtain ⟨out, hok, hspec⟩ := hloop 5 0#usize rfl (by decide) st
  refine ⟨out, hok, fun idx hidx => ?_⟩
  simpa using hspec idx hidx

private theorem theta_apply_spec (st : Array Std.U64 25#usize) (c : Array Std.U64 5#usize) :
    ∃ st1 : Array Std.U64 25#usize,
      keccak.backends.soft.keccak_p_inline_loop0_loop1
        { start := 0#usize, «end» := 5#usize }
        { start := 0#usize, «end» := 5#usize }
        st c = ok st1 ∧
      ∀ idx (hidx : idx < 25),
        st1.val[idx]'(by rw [st1.property]; simp; omega) =
          (st.val[idx]'(by rw [st.property]; simp; omega)) ^^^ thetaD c (idx % 5) := by
  have hloop : ∀ (rem : ℕ) (start : Std.Usize), rem = 5 - start.val → start.val ≤ 5 →
      ∀ (acc : Array Std.U64 25#usize),
      ∃ out : Array Std.U64 25#usize,
        keccak.backends.soft.keccak_p_inline_loop0_loop1
          { start := 0#usize, «end» := 5#usize } { start := start, «end» := 5#usize } acc c = ok out ∧
        ∀ idx (hidx : idx < 25),
          out.val[idx]'(by rw [out.property]; simp; omega) =
            if start.val ≤ idx % 5 then
              (acc.val[idx]'(by rw [acc.property]; simp; omega)) ^^^ thetaD c (idx % 5)
            else acc.val[idx]'(by rw [acc.property]; simp; omega) := by
    intro rem
    induction rem with
    | zero =>
      intro start hrem hle acc
      refine ⟨acc, ?_, ?_⟩
      · unfold keccak.backends.soft.keccak_p_inline_loop0_loop1
        apply loop_step_done
        dsimp only; unfold keccak.backends.soft.keccak_p_inline_loop0_loop1.body
        rw [range_next_ge start 5#usize (by simp; omega), bind_ok]; rfl
      · intro idx hidx; rw [ite_eq_right (by omega)]
    | succ r ih =>
      intro start hrem hle acc
      have hs : start.val < 5 := by omega
      obtain ⟨start1, hnext, hs1⟩ := range_next_lt start 5#usize (by simp; omega)
      obtain ⟨i, hi_eq, hi_val⟩ := usize_add_ok start 4#usize (by have := start.hBounds; scalar_tac)
      obtain ⟨i1, hi1_eq, hi1_val⟩ := usize_rem_ok i 5#usize (by decide)
      have hi1_val' : i1.val = (start.val + 4) % 5 := by simp at hi_val hi1_val; omega
      have ht1 := array_index_ok c i1 (by simp; omega)
      obtain ⟨i2, hi2_eq, hi2_val⟩ := usize_add_ok start 1#usize (by have := start.hBounds; scalar_tac)
      obtain ⟨i3, hi3_eq, hi3_val⟩ := usize_rem_ok i2 5#usize (by decide)
      have hi3_val' : i3.val = (start.val + 1) % 5 := by simp at hi2_val hi3_val; omega
      have hi4 := array_index_ok c i3 (by simp; omega)
      set t1 := c.val[i1.val]'(by rw [c.property]; simp; omega)
      set w2 := c.val[i3.val]'(by rw [c.property]; simp; omega)
      set t2 : Std.U64 := core.num.U64.rotate_left w2 1#u32
      obtain ⟨acc1, hinner, hacc1⟩ := theta_apply_inner_spec start hs t1 t2 acc
      obtain ⟨out, hloop', hout⟩ := ih start1 (by omega) (by omega) acc1
      refine ⟨out, ?_, ?_⟩
      · unfold keccak.backends.soft.keccak_p_inline_loop0_loop1
        apply loop_step_cont (a' := ({ start := start1, «end» := 5#usize }, acc1))
        · dsimp only; unfold keccak.backends.soft.keccak_p_inline_loop0_loop1.body
          apply bind_step hnext
          change (do
            let i ← start + 4#usize
            let i1 ← i % 5#usize
            let t1 ← Array.index_usize c i1
            let i2 ← start + 1#usize
            let i3 ← i2 % 5#usize
            let i4 ← Array.index_usize c i3
            let t2 ← U64.Insts.KeccakBackendsSoftLaneSize.rotate_left i4 1#u32
            let state1 ← keccak.backends.soft.keccak_p_inline_loop0_loop1_loop0
              { start := 0#usize, «end» := 5#usize } acc start t1 t2
            ok (cont (({ start := start1, «end» := 5#usize } : core.ops.range.Range Std.Usize), state1))) = _
          simp only [hi_eq, bind_tc_ok, hi1_eq, ht1, hi2_eq, hi3_eq, hi4,
            U64.Insts.KeccakBackendsSoftLaneSize.rotate_left]
          rw [show core.num.U64.rotate_left w2 1#u32 = t2 from rfl, hinner, bind_tc_ok]
        · exact hloop'
      · intro idx hidx
        rw [hout idx hidx]
        by_cases hge : start.val ≤ idx % 5
        · rw [ite_eq_left hge]
          by_cases hgt : start1.val ≤ idx % 5
          · rw [ite_eq_left hgt, hacc1 idx hidx, ite_eq_right (by omega)]
          · have heq : idx % 5 = start.val := by omega
            rw [ite_eq_right hgt, hacc1 idx hidx, ite_eq_left heq]
            simp only [thetaD, heq, t1, t2, w2, hi1_val', hi3_val']
            rfl
        · rw [ite_eq_right hge, ite_eq_right (by omega), hacc1 idx hidx, ite_eq_right (by omega)]
  obtain ⟨out, hok, hspec⟩ := hloop 5 0#usize rfl (by decide) st
  refine ⟨out, hok, fun idx hidx => ?_⟩
  simpa using hspec idx hidx

/-! ## Part 4: Rho-Pi cycle (`loop0_loop2`) -/

private theorem rho_pi_step (st : Array Std.U64 25#usize) (arr : Array Std.U64 5#usize)
    (last : Std.U64) (x : Std.Usize) (hx : x.val < 24) :
    ∃ x1 : Std.Usize,
      x1.val = x.val + 1 ∧
      let pi := keccak.consts.PI.val[x.val]'(by rw [keccak.consts.PI.property]; simp; omega)
      let rho := keccak.consts.RHO.val[x.val]'(by rw [keccak.consts.RHO.property]; simp; omega)
      (hpi : pi.val < 25) →
      let saved := st.val[pi.val]'(by rw [st.property]; simp; omega)
      keccak.backends.soft.keccak_p_inline_loop0_loop2.body { start := x, «end» := 24#usize } st arr last =
        ok (cont ({ start := x1, «end» := 24#usize },
          Std.Array.set st pi (core.num.U64.rotate_left last rho),
          Std.Array.set arr 0#usize saved,
          saved)) := by
  obtain ⟨x1, hnext, hx1⟩ := range_next_lt x 24#usize (by simp; omega)
  have hpi_ok := array_index_ok keccak.consts.PI x (by simp; omega)
  have hrho_ok := array_index_ok keccak.consts.RHO x (by simp; omega)
  refine ⟨x1, hx1, fun hpi => ?_⟩
  set pi := keccak.consts.PI.val[x.val]'(by rw [keccak.consts.PI.property]; simp; omega)
  set rho := keccak.consts.RHO.val[x.val]'(by rw [keccak.consts.RHO.property]; simp; omega)
  set saved := st.val[pi.val]'(by rw [st.property]; simp; omega)
  have hst_idx := array_index_ok st pi (by simp; omega)
  have harr_mut := array_index_mut_ok arr 0#usize (by decide)
  have hst_mut := array_index_mut_ok st pi (by simp; omega)
  have harr1_idx : Array.index_usize (Std.Array.set arr 0#usize saved) 0#usize = ok saved := by
    rw [array_index_ok _ 0#usize (by decide)]
    simp [Std.Array.set, Array.from_val]
  unfold keccak.backends.soft.keccak_p_inline_loop0_loop2.body
  apply bind_step hnext
  change (do
    let i ← Array.index_usize keccak.consts.PI x
    let i1 ← Array.index_usize st i
    let (_, back0) ← Array.index_mut_usize arr 0#usize
    let i2 ← Array.index_usize keccak.consts.RHO x
    let i3 ← U64.Insts.KeccakBackendsSoftLaneSize.rotate_left last i2
    let (_, back1) ← Array.index_mut_usize st i
    let arr1 := back0 i1
    let last1 ← Array.index_usize arr1 0#usize
    let st1 := back1 i3
    ok (cont (({ start := x1, «end» := 24#usize } : core.ops.range.Range Std.Usize), st1, arr1, last1))) = _
  simp only [hpi_ok, bind_tc_ok, hst_idx, harr_mut, hrho_ok,
    U64.Insts.KeccakBackendsSoftLaneSize.rotate_left, hst_mut]
  rw [show st.val[pi.val]'(by rw [st.property]; simp; exact hpi) = saved from rfl, harr1_idx, bind_tc_ok]

private theorem pi_lt_25 (k : ℕ) (hk : k < 24) :
    (keccak.consts.PI.val[k]'(by rw [keccak.consts.PI.property]; exact hk)).val < 25 := by
  have h : ∀ j : Fin 24, (keccak.consts.PI.val[j.val]'(by rw [keccak.consts.PI.property]; exact j.isLt)).val < 25 := by
    unfold keccak.consts.PI
    decide
  exact h ⟨k, hk⟩

private theorem rho_pi_spec (st : Array Std.U64 25#usize) (arr : Array Std.U64 5#usize) :
    ∃ (st2 : Array Std.U64 25#usize) (arr2 : Array Std.U64 5#usize),
      keccak.backends.soft.keccak_p_inline_loop0_loop2
        { start := 0#usize, «end» := 24#usize } st arr
        (st.val[1]'(by rw [st.property]; decide)) = ok (st2, arr2) ∧
      stateToVcvio st2 =
        (List.range 25).foldl
          (fun B' i => B'.set! VCVio.Algorithms.Keccak.piLUT[i]!
            (VCVio.Algorithms.Keccak.rotl64 (stateToVcvio st)[i]! VCVio.Algorithms.Keccak.rhoLUT[i]!))
          (_root_.Array.replicate 25 0) := by
  let srcLane (k : ℕ) (hk : k < 24) : ℕ :=
    if k = 0 then 1 else (keccak.consts.PI.val[k - 1]'(by rw [keccak.consts.PI.property]; simp; omega)).val
  have hpi_nodup : ∀ i j : Fin 24, i ≠ j →
      (keccak.consts.PI.val[i.val]'(by rw [keccak.consts.PI.property]; exact i.isLt)).val ≠
      (keccak.consts.PI.val[j.val]'(by rw [keccak.consts.PI.property]; exact j.isLt)).val := by
    unfold keccak.consts.PI; decide
  have hpi_ne0 : ∀ i : Fin 24,
      (keccak.consts.PI.val[i.val]'(by rw [keccak.consts.PI.property]; exact i.isLt)).val ≠ 0 := by
    unfold keccak.consts.PI; decide
  have hloop : ∀ (rem : ℕ) (start : Std.Usize), rem = 24 - start.val → start.val ≤ 24 →
      ∀ (curSt : Array Std.U64 25#usize) (curArr : Array Std.U64 5#usize) (curLast : Std.U64),
      (curSt.val[0]'(by rw [curSt.property]; decide) = st.val[0]'(by rw [st.property]; decide)) →
      (∀ (j : Fin 24),
        let pj := (keccak.consts.PI.val[j.val]'(by rw [keccak.consts.PI.property]; exact j.isLt)).val
        let rj := keccak.consts.RHO.val[j.val]'(by rw [keccak.consts.RHO.property]; exact j.isLt)
        let sj := srcLane j.val j.isLt
        (hsj : sj < 25) →
        curSt.val[pj]'(by rw [curSt.property]; simp; exact pi_lt_25 j.val j.isLt) =
          if j.val < start.val then
            core.num.U64.rotate_left (st.val[sj]'(by rw [st.property]; simp; exact hsj)) rj
          else
            st.val[pj]'(by rw [st.property]; simp; exact pi_lt_25 j.val j.isLt)) →
      (∀ (hs : start.val < 24),
        curLast = st.val[srcLane start.val hs]'(by
          rw [st.property]; simp; unfold srcLane; split_ifs
          · decide
          · exact pi_lt_25 (start.val - 1) (by omega))) →
      ∃ (st2 : Array Std.U64 25#usize) (arr2 : Array Std.U64 5#usize),
        keccak.backends.soft.keccak_p_inline_loop0_loop2
          { start := start, «end» := 24#usize } curSt curArr curLast = ok (st2, arr2) ∧
        st2.val[0]'(by rw [st2.property]; decide) = st.val[0]'(by rw [st.property]; decide) ∧
        ∀ (j : Fin 24),
          let pj := (keccak.consts.PI.val[j.val]'(by rw [keccak.consts.PI.property]; exact j.isLt)).val
          let rj := keccak.consts.RHO.val[j.val]'(by rw [keccak.consts.RHO.property]; exact j.isLt)
          let sj := srcLane j.val j.isLt
          (hsj : sj < 25) →
          st2.val[pj]'(by rw [st2.property]; simp; exact pi_lt_25 j.val j.isLt) =
            core.num.U64.rotate_left (st.val[sj]'(by rw [st.property]; simp; exact hsj)) rj := by
    intro rem
    induction rem with
    | zero =>
      intro start hrem hle curSt curArr curLast h0 hj _
      refine ⟨curSt, curArr, ?_, h0, fun j hsj => ?_⟩
      · unfold keccak.backends.soft.keccak_p_inline_loop0_loop2
        apply loop_step_done
        dsimp only; unfold keccak.backends.soft.keccak_p_inline_loop0_loop2.body
        rw [range_next_ge start 24#usize (by simp; omega), bind_ok]; rfl
      · have := hj j hsj
        rw [ite_eq_left (by omega)] at this
        exact this
    | succ r ih =>
      intro start hrem hle curSt curArr curLast h0 hj hlast
      have hs : start.val < 24 := by omega
      obtain ⟨s1, hs1, hstep⟩ := rho_pi_step curSt curArr curLast start hs
      set pi := keccak.consts.PI.val[start.val]'(by rw [keccak.consts.PI.property]; simp; exact hs)
      set rho := keccak.consts.RHO.val[start.val]'(by rw [keccak.consts.RHO.property]; simp; exact hs)
      have hpi_lt := pi_lt_25 start.val hs
      set saved := curSt.val[pi.val]'(by rw [curSt.property]; simp; exact hpi_lt)
      set nxtSt := Std.Array.set curSt pi (core.num.U64.rotate_left curLast rho)
      set nxtArr := Std.Array.set curArr 0#usize saved
      have hsrc_lt : srcLane start.val hs < 25 := by
        unfold srcLane; split_ifs
        · decide
        · exact pi_lt_25 (start.val - 1) (by omega)
      have hsaved_eq : saved = st.val[pi.val]'(by rw [st.property]; simp; exact hpi_lt) := by
        have := hj ⟨start.val, hs⟩ hsrc_lt
        rw [ite_eq_right (Nat.lt_irrefl _)] at this
        exact this
      obtain ⟨st2, arr2, hloop', h2_0, h2_j⟩ := ih s1 (by omega) (by omega) nxtSt nxtArr saved
        (by
          simp only [nxtSt, Std.Array.set, Array.from_val]
          rw [List.getElem_set_ne (hpi_ne0 ⟨start.val, hs⟩)]
          exact h0)
        (fun j hsj => by
          simp only [nxtSt, Std.Array.set, Array.from_val]
          by_cases hjeq : j.val = start.val
          · have hfin : j = ⟨start.val, hs⟩ := Fin.ext hjeq
            subst hfin
            rw [List.getElem_set_self, ite_eq_left (by omega), hlast hs]
          · have hne : pi.val ≠ (keccak.consts.PI.val[j.val]'(by rw [keccak.consts.PI.property]; exact j.isLt)).val :=
              hpi_nodup ⟨start.val, hs⟩ j (fun h => hjeq (congrArg Fin.val h).symm)
            rw [List.getElem_set_ne hne, hj j hsj]
            by_cases hlt : j.val < start.val
            · rw [ite_eq_left hlt, ite_eq_left (by omega)]
            · rw [ite_eq_right hlt, ite_eq_right (by omega)])
        (fun hs1_lt => by
          have : srcLane s1.val hs1_lt = pi.val := by
            unfold srcLane
            rw [ite_eq_right (by omega)]
            congr 1; congr 1; omega
          simp only [this]; exact hsaved_eq)
      refine ⟨st2, arr2, ?_, h2_0, h2_j⟩
      unfold keccak.backends.soft.keccak_p_inline_loop0_loop2
      apply loop_step_cont (a' := ({ start := s1, «end» := 24#usize }, nxtSt, nxtArr, saved))
      · dsimp only; exact hstep hpi_lt
      · exact hloop'
  obtain ⟨st2, arr2, hok, h0, hj⟩ := hloop 24 0#usize rfl (by decide) st arr
    (st.val[1]'(by rw [st.property]; decide)) rfl
    (fun j hsj => by rw [ite_eq_right (by simp)])
    (fun _ => rfl)
  refine ⟨st2, arr2, hok, ?_⟩
  have hrange25 : List.range 25 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
      15, 16, 17, 18, 19, 20, 21, 22, 23, 24] := by decide
  have hpiLUT : VCVio.Algorithms.Keccak.piLUT = #[0, 10, 20, 5, 15, 16, 1, 11, 21, 6, 7, 17, 2, 12, 22, 23, 8,
      18, 3, 13, 14, 24, 9, 19, 4] := by decide
  have hrep25 : _root_.Array.replicate 25 (0 : UInt64) = #[0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by simp [_root_.Array.replicate, List.replicate]
  have hfold : (List.range 25).foldl
      (fun B' k => B'.set! VCVio.Algorithms.Keccak.piLUT[k]!
        (VCVio.Algorithms.Keccak.rotl64 (stateToVcvio st)[k]! VCVio.Algorithms.Keccak.rhoLUT[k]!))
      (_root_.Array.replicate 25 0) =
    let g := fun k => VCVio.Algorithms.Keccak.rotl64 (stateToVcvio st)[k]! VCVio.Algorithms.Keccak.rhoLUT[k]!
    #[g 0, g 6, g 12, g 18, g 24, g 3, g 9, g 10, g 16, g 22, g 1, g 7, g 13, g 19, g 20,
      g 4, g 5, g 11, g 17, g 23, g 2, g 8, g 14, g 15, g 21] := by
    simp only [hrange25, hpiLUT, hrep25, List.foldl_cons, List.foldl_nil]; simp
  rw [hfold]
  apply _root_.Array.ext
  · simp [stateToVcvio_size]
  · intro i hi1 hi2
    have hi25 : i < 25 := by rwa [stateToVcvio_size] at hi1
    have hrot0 : VCVio.Algorithms.Keccak.rotl64 (stateToVcvio st)[0]! 0 = (stateToVcvio st)[0]! := by
      apply UInt64.eq_of_toBitVec_eq; unfold VCVio.Algorithms.Keccak.rotl64; simp
    have lane_eq : ∀ (j : Fin 24) (pi_val src_val rho_val : ℕ),
        (keccak.consts.PI.val[j.val]'(by rw [keccak.consts.PI.property]; exact j.isLt)).val = pi_val →
        srcLane j.val j.isLt = src_val →
        (keccak.consts.RHO.val[j.val]'(by rw [keccak.consts.RHO.property]; exact j.isLt)).val = rho_val →
        VCVio.Algorithms.Keccak.rhoLUT[src_val]! = rho_val →
        (hpi : pi_val < 25) → (hsrc : src_val < 25) → (hrho0 : 0 < rho_val) → (hrho64 : rho_val < 64) →
        u64ToVcvio (st2.val[pi_val]'(by rw [st2.property]; exact hpi)) =
          VCVio.Algorithms.Keccak.rotl64 (stateToVcvio st)[src_val]! VCVio.Algorithms.Keccak.rhoLUT[src_val]! := by
      intro j pi_val src_val rho_val hpi_eq hsrc_eq hrho_eq hrho_lut hpi hsrc hrho0 hrho64
      have hsj : srcLane j.val j.isLt < 25 := by omega
      have h := hj j hsj
      have h1 : st2.val[pi_val]'(by rw [st2.property]; exact hpi) =
          core.num.U64.rotate_left (st.val[src_val]'(by rw [st.property]; exact hsrc))
            (keccak.consts.RHO.val[j.val]'(by rw [keccak.consts.RHO.property]; exact j.isLt)) := by
        simpa only [hpi_eq, hsrc_eq] using h
      rw [h1, hrho_lut, stateToVcvio_getElem! st src_val hsrc]
      change u64ToVcvio ⟨(st.val[src_val]'(by rw [st.property]; exact hsrc)).bv.rotateLeft
        (keccak.consts.RHO.val[j.val]'(by rw [keccak.consts.RHO.property]; exact j.isLt)).val⟩ = _
      rw [hrho_eq]
      exact u64ToVcvio_rotl _ rho_val hrho0 hrho64
    have check_lane : ∀ (j : Fin 24) (pi_val src_val rho_val : ℕ),
        (keccak.consts.PI.val[j.val]'(by rw [keccak.consts.PI.property]; exact j.isLt)).val = pi_val →
        srcLane j.val j.isLt = src_val →
        (keccak.consts.RHO.val[j.val]'(by rw [keccak.consts.RHO.property]; exact j.isLt)).val = rho_val →
        VCVio.Algorithms.Keccak.rhoLUT[src_val]! = rho_val →
        (hpi : pi_val < 25) → (hsrc : src_val < 25) → (hrho0 : 0 < rho_val) → (hrho64 : rho_val < 64) →
        (stateToVcvio st2)[pi_val]'(by rw [stateToVcvio_size]; exact hpi) =
          VCVio.Algorithms.Keccak.rotl64 (stateToVcvio st)[src_val]! VCVio.Algorithms.Keccak.rhoLUT[src_val]! := by
      intro j pi_val src_val rho_val h1 h2 h3 h4 h5 h6 h7 h8
      simpa only [stateToVcvio, List.getElem_toArray, List.getElem_map] using
        lane_eq j pi_val src_val rho_val h1 h2 h3 h4 h5 h6 h7 h8
    interval_cases i
    · simp only [stateToVcvio, List.getElem_toArray, List.getElem_map, h0, VCVio.Algorithms.Keccak.rhoLUT]
      simpa [stateToVcvio_getElem! st 0 (by decide)] using hrot0.symm
    · exact check_lane ⟨23, by decide⟩ 1 6 44 (by unfold keccak.consts.PI; decide) (by unfold srcLane keccak.consts.PI; decide) (by unfold keccak.consts.RHO; decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact check_lane ⟨17, by decide⟩ 2 12 43 (by unfold keccak.consts.PI; decide) (by unfold srcLane keccak.consts.PI; decide) (by unfold keccak.consts.RHO; decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact check_lane ⟨5, by decide⟩ 3 18 21 (by unfold keccak.consts.PI; decide) (by unfold srcLane keccak.consts.PI; decide) (by unfold keccak.consts.RHO; decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact check_lane ⟨11, by decide⟩ 4 24 14 (by unfold keccak.consts.PI; decide) (by unfold srcLane keccak.consts.PI; decide) (by unfold keccak.consts.RHO; decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact check_lane ⟨6, by decide⟩ 5 3 28 (by unfold keccak.consts.PI; decide) (by unfold srcLane keccak.consts.PI; decide) (by unfold keccak.consts.RHO; decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact check_lane ⟨22, by decide⟩ 6 9 20 (by unfold keccak.consts.PI; decide) (by unfold srcLane keccak.consts.PI; decide) (by unfold keccak.consts.RHO; decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact check_lane ⟨1, by decide⟩ 7 10 3 (by unfold keccak.consts.PI; decide) (by unfold srcLane keccak.consts.PI; decide) (by unfold keccak.consts.RHO; decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact check_lane ⟨8, by decide⟩ 8 16 45 (by unfold keccak.consts.PI; decide) (by unfold srcLane keccak.consts.PI; decide) (by unfold keccak.consts.RHO; decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact check_lane ⟨21, by decide⟩ 9 22 61 (by unfold keccak.consts.PI; decide) (by unfold srcLane keccak.consts.PI; decide) (by unfold keccak.consts.RHO; decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact check_lane ⟨0, by decide⟩ 10 1 1 (by unfold keccak.consts.PI; decide) (by unfold srcLane keccak.consts.PI; decide) (by unfold keccak.consts.RHO; decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact check_lane ⟨2, by decide⟩ 11 7 6 (by unfold keccak.consts.PI; decide) (by unfold srcLane keccak.consts.PI; decide) (by unfold keccak.consts.RHO; decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact check_lane ⟨16, by decide⟩ 12 13 25 (by unfold keccak.consts.PI; decide) (by unfold srcLane keccak.consts.PI; decide) (by unfold keccak.consts.RHO; decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact check_lane ⟨15, by decide⟩ 13 19 8 (by unfold keccak.consts.PI; decide) (by unfold srcLane keccak.consts.PI; decide) (by unfold keccak.consts.RHO; decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact check_lane ⟨19, by decide⟩ 14 20 18 (by unfold keccak.consts.PI; decide) (by unfold srcLane keccak.consts.PI; decide) (by unfold keccak.consts.RHO; decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact check_lane ⟨12, by decide⟩ 15 4 27 (by unfold keccak.consts.PI; decide) (by unfold srcLane keccak.consts.PI; decide) (by unfold keccak.consts.RHO; decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact check_lane ⟨7, by decide⟩ 16 5 36 (by unfold keccak.consts.PI; decide) (by unfold srcLane keccak.consts.PI; decide) (by unfold keccak.consts.RHO; decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact check_lane ⟨3, by decide⟩ 17 11 10 (by unfold keccak.consts.PI; decide) (by unfold srcLane keccak.consts.PI; decide) (by unfold keccak.consts.RHO; decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact check_lane ⟨4, by decide⟩ 18 17 15 (by unfold keccak.consts.PI; decide) (by unfold srcLane keccak.consts.PI; decide) (by unfold keccak.consts.RHO; decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact check_lane ⟨14, by decide⟩ 19 23 56 (by unfold keccak.consts.PI; decide) (by unfold srcLane keccak.consts.PI; decide) (by unfold keccak.consts.RHO; decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact check_lane ⟨18, by decide⟩ 20 2 62 (by unfold keccak.consts.PI; decide) (by unfold srcLane keccak.consts.PI; decide) (by unfold keccak.consts.RHO; decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact check_lane ⟨9, by decide⟩ 21 8 55 (by unfold keccak.consts.PI; decide) (by unfold srcLane keccak.consts.PI; decide) (by unfold keccak.consts.RHO; decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact check_lane ⟨20, by decide⟩ 22 14 39 (by unfold keccak.consts.PI; decide) (by unfold srcLane keccak.consts.PI; decide) (by unfold keccak.consts.RHO; decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact check_lane ⟨13, by decide⟩ 23 15 41 (by unfold keccak.consts.PI; decide) (by unfold srcLane keccak.consts.PI; decide) (by unfold keccak.consts.RHO; decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact check_lane ⟨10, by decide⟩ 24 21 2 (by unfold keccak.consts.PI; decide) (by unfold srcLane keccak.consts.PI; decide) (by unfold keccak.consts.RHO; decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## Part 5: Chi (`loop0_loop3`) -/

private theorem chi_inner_spec (row : Array Std.U64 5#usize) (y : Std.Usize) (hy : y.val + 5 ≤ 25)
    (st : Array Std.U64 25#usize) :
    ∃ st1 : Array Std.U64 25#usize,
      keccak.backends.soft.keccak_p_inline_loop0_loop3_loop0
        { start := 0#usize, «end» := 5#usize } st row y = ok st1 ∧
      ∀ idx (hidx : idx < 25),
        st1.val[idx]'(by rw [st1.property]; simp; omega) =
          if h : y.val ≤ idx ∧ idx < y.val + 5 then
            let x := idx - y.val
            (row.val[x]'(by rw [row.property]; simp; omega)) ^^^
              ((~~~(row.val[(x + 1) % 5]'(by rw [row.property]; simp; omega))) &&&
               (row.val[(x + 2) % 5]'(by rw [row.property]; simp; omega)))
          else st.val[idx]'(by rw [st.property]; simp; omega) := by
  have hloop : ∀ (rem : ℕ) (start : Std.Usize), rem = 5 - start.val → start.val ≤ 5 →
      ∀ (acc : Array Std.U64 25#usize),
      ∃ out : Array Std.U64 25#usize,
        keccak.backends.soft.keccak_p_inline_loop0_loop3_loop0
          { start := start, «end» := 5#usize } acc row y = ok out ∧
        ∀ idx (hidx : idx < 25),
          out.val[idx]'(by rw [out.property]; simp; omega) =
            if h : y.val + start.val ≤ idx ∧ idx < y.val + 5 then
              let x := idx - y.val
              (row.val[x]'(by rw [row.property]; simp; omega)) ^^^
                ((~~~(row.val[(x + 1) % 5]'(by rw [row.property]; simp; omega))) &&&
                 (row.val[(x + 2) % 5]'(by rw [row.property]; simp; omega)))
            else acc.val[idx]'(by rw [acc.property]; simp; omega) := by
    intro rem
    induction rem with
    | zero =>
      intro start hrem hle acc
      refine ⟨acc, ?_, ?_⟩
      · unfold keccak.backends.soft.keccak_p_inline_loop0_loop3_loop0
        apply loop_step_done
        dsimp only; unfold keccak.backends.soft.keccak_p_inline_loop0_loop3_loop0.body
        rw [range_next_ge start 5#usize (by simp; omega), bind_ok]; rfl
      · intro idx hidx; rw [dite_eq_right (by omega)]
    | succ r ih =>
      intro start hrem hle acc
      have hs : start.val < 5 := by omega
      obtain ⟨start1, hnext, hs1⟩ := range_next_lt start 5#usize (by simp; omega)
      obtain ⟨i, hi_eq, hi_val⟩ := usize_add_ok start 1#usize (by have := start.hBounds; scalar_tac)
      obtain ⟨i1, hi1_eq, hi1_val⟩ := usize_rem_ok i 5#usize (by decide)
      have hi1_val' : i1.val = (start.val + 1) % 5 := by simp at hi_val hi1_val; omega
      have hi2 := array_index_ok row i1 (by simp; omega)
      obtain ⟨i3, hi3_eq, hi3_val⟩ := usize_add_ok start 2#usize (by have := start.hBounds; scalar_tac)
      obtain ⟨i4, hi4_eq, hi4_val⟩ := usize_rem_ok i3 5#usize (by decide)
      have hi4_val' : i4.val = (start.val + 2) % 5 := by simp at hi3_val hi4_val; omega
      have ht2 := array_index_ok row i4 (by simp; omega)
      have hi5 := array_index_ok row start (by simp; omega)
      obtain ⟨i8, hi8_eq, hi8_val⟩ := usize_add_ok y start (by have := y.hBounds; scalar_tac)
      have hi8_val' : i8.val = y.val + start.val := by omega
      have hmut := array_index_mut_ok acc i8 (by simp; omega)
      set v := (row.val[start.val]'(by rw [row.property]; simp; omega)) ^^^
        ((~~~(row.val[i1.val]'(by rw [row.property]; simp; omega))) &&&
         (row.val[i4.val]'(by rw [row.property]; simp; omega)))
      let acc1 := Std.Array.set acc i8 v
      obtain ⟨out, hloop', hout⟩ := ih start1 (by omega) (by omega) acc1
      refine ⟨out, ?_, ?_⟩
      · unfold keccak.backends.soft.keccak_p_inline_loop0_loop3_loop0
        apply loop_step_cont (a' := ({ start := start1, «end» := 5#usize }, acc1))
        · dsimp only; unfold keccak.backends.soft.keccak_p_inline_loop0_loop3_loop0.body
          apply bind_step hnext
          change (do
            let i ← start + 1#usize
            let i1 ← i % 5#usize
            let i2 ← Array.index_usize row i1
            let t1 ← U64.Insts.CoreOpsBitNot.not i2
            let i3 ← start + 2#usize
            let i4 ← i3 % 5#usize
            let t2 ← Array.index_usize row i4
            let i5 ← Array.index_usize row start
            let i6 ← U64.Insts.CoreOpsBitBitAndU64.bitand t1 t2
            let i7 ← U64.Insts.CoreOpsBitBitXorU64.bitxor i5 i6
            let i8 ← y + start
            let (_, back) ← Array.index_mut_usize acc i8
            ok (cont (({ start := start1, «end» := 5#usize } : core.ops.range.Range Std.Usize), back i7))) = _
          simp only [hi_eq, bind_tc_ok, hi1_eq, hi2, U64.Insts.CoreOpsBitNot.not, hi3_eq, hi4_eq,
            ht2, hi5, U64.Insts.CoreOpsBitBitAndU64.bitand, U64.Insts.CoreOpsBitBitXorU64.bitxor,
            hi8_eq, hmut]
          rfl
        · exact hloop'
      · intro idx hidx
        rw [hout idx hidx]
        by_cases hcond : y.val + start.val ≤ idx ∧ idx < y.val + 5
        · rw [dite_eq_left hcond]
          by_cases hgt : y.val + start1.val ≤ idx ∧ idx < y.val + 5
          · rw [dite_eq_left hgt]
          · rw [dite_eq_right hgt]
            have heq : idx = i8.val := by omega
            subst heq
            simp only [acc1, Std.Array.set, Array.from_val, List.getElem_set_self, v, hi8_val',
              hi1_val', hi4_val', Nat.add_sub_cancel_left]
        · rw [dite_eq_right hcond, dite_eq_right (by omega)]
          simp only [acc1, Std.Array.set, Array.from_val]
          rw [List.getElem_set_ne (by omega : i8.val ≠ idx)]
  obtain ⟨out, hok, hspec⟩ := hloop 5 0#usize rfl (by decide) st
  refine ⟨out, hok, fun idx hidx => ?_⟩
  simpa using hspec idx hidx

private theorem copy_row_5_ok (st : Array Std.U64 25#usize) (arr : Array Std.U64 5#usize)
    (y : Std.Usize) (hy : y.val + 5 ≤ 25) :
    ∃ (s1 s2 : Slice Std.U64) (row : Array Std.U64 5#usize),
      Aeneas.Std.Mono.array_index_range_from st { start := y } = ok s1 ∧
      Aeneas.Std.Mono.slice_index_range_to s1 { «end» := 5#usize } = ok s2 ∧
      Aeneas.Std.Mono.slice_copy_from_slice (Array.to_slice arr) s2 = ok s2 ∧
      arr.from_slice s2 = row ∧
      ∀ x (hx : x < 5), row.val[x]'(by rw [row.property]; simp; omega) =
        st.val[y.val + x]'(by rw [st.property]; simp; omega) := by
  set s1 : Slice Std.U64 := (Array.to_slice st).drop y
  have hs1_ok : Aeneas.Std.Mono.array_index_range_from st { start := y } = ok s1 := by
    unfold Aeneas.Std.Mono.array_index_range_from Aeneas.Std.Mono.slice_index_range_from
      core.slice.index.SliceIndexRangeFromUsizeSlice.index
    have hcond : y.val ≤ (Array.to_slice st).length := by
      simp [Slice.length, Array.to_slice, Slice.from_val, st.property]; omega
    simp only [hcond, ↓reduceIte]; rfl
  have hs1_len : s1.val.length = 25 - y.val := by
    simp [s1, Slice.drop, Slice.from_val, Array.to_slice, st.property]
  have hs2_bound : (List.slice 0 (5#usize).val s1.val).length ≤ Std.Usize.max := by
    unfold List.slice; simp [hs1_len]; scalar_tac
  set s2 : Slice Std.U64 := Slice.from (List.slice 0 (5#usize).val s1.val) hs2_bound
  have hs2_ok : Aeneas.Std.Mono.slice_index_range_to s1 { «end» := 5#usize } = ok s2 := by
    unfold Aeneas.Std.Mono.slice_index_range_to core.slice.index.SliceIndexRangeToUsizeSlice.index
    have hcond : (5#usize).val ≤ s1.length := by
      simp [Slice.length, hs1_len]; omega
    simp only [hcond, ↓reduceIte]; rfl
  have hs2_len : s2.val.length = 5 := by
    simp only [s2, Slice.from_val, List.slice, List.drop_zero, List.length_take]
    simp [hs1_len]; omega
  have hcopy : Aeneas.Std.Mono.slice_copy_from_slice (Array.to_slice arr) s2 = ok s2 := by
    unfold Aeneas.Std.Mono.slice_copy_from_slice core.slice.Slice.copy_from_slice
    have hlen : (Array.to_slice arr).len = s2.len := by
      apply UScalar.eq_of_val_eq
      simp [Slice.len, Array.to_slice, Slice.from_val, arr.property, hs2_len]
    simp only [hlen, ↓reduceIte]
  let row : Array Std.U64 5#usize := Array.from s2.val (by simp [hs2_len])
  have hfrom : arr.from_slice s2 = row := by
    unfold Array.from_slice
    have h : s2.val.length = (5#usize).val := by simp [hs2_len]
    rw [dite_eq_left h]
  refine ⟨s1, s2, row, hs1_ok, hs2_ok, hcopy, hfrom, fun x hx => ?_⟩
  simp only [row, Array.from_val, s2, s1, Slice.drop, Slice.from_val, List.slice, List.drop_zero,
    Array.to_slice, List.getElem_take, List.getElem_drop]

private theorem chi_spec (st : Array Std.U64 25#usize) (arr : Array Std.U64 5#usize) :
    ∃ st3 : Array Std.U64 25#usize,
      keccak.backends.soft.keccak_p_inline_loop0_loop3
        { start := 0#usize, «end» := 5#usize }
        { start := 0#usize, «end» := 5#usize }
        st arr = ok st3 ∧
      ∀ idx (hidx : idx < 25),
        st3.val[idx]'(by rw [st3.property]; simp; omega) =
          let x := idx % 5
          let y := idx / 5
          (st.val[idx]'(by rw [st.property]; simp; omega)) ^^^
            ((~~~(st.val[(x + 1) % 5 + 5 * y]'(by rw [st.property]; simp; omega))) &&&
             (st.val[(x + 2) % 5 + 5 * y]'(by rw [st.property]; simp; omega))) := by
  have hloop : ∀ (rem : ℕ) (start : Std.Usize), rem = 5 - start.val → start.val ≤ 5 →
      ∀ (acc : Array Std.U64 25#usize) (curArr : Array Std.U64 5#usize),
      ∃ out : Array Std.U64 25#usize,
        keccak.backends.soft.keccak_p_inline_loop0_loop3
          { start := 0#usize, «end» := 5#usize } { start := start, «end» := 5#usize } acc curArr = ok out ∧
        ∀ idx (hidx : idx < 25),
          out.val[idx]'(by rw [out.property]; simp; omega) =
            if start.val ≤ idx / 5 then
              let x := idx % 5
              let y := idx / 5
              (acc.val[idx]'(by rw [acc.property]; simp; omega)) ^^^
                ((~~~(acc.val[(x + 1) % 5 + 5 * y]'(by rw [acc.property]; simp; omega))) &&&
                 (acc.val[(x + 2) % 5 + 5 * y]'(by rw [acc.property]; simp; omega)))
            else acc.val[idx]'(by rw [acc.property]; simp; omega) := by
    intro rem
    induction rem with
    | zero =>
      intro start hrem hle acc curArr
      refine ⟨acc, ?_, ?_⟩
      · unfold keccak.backends.soft.keccak_p_inline_loop0_loop3
        apply loop_step_done
        dsimp only; unfold keccak.backends.soft.keccak_p_inline_loop0_loop3.body
        rw [range_next_ge start 5#usize (by simp; omega), bind_ok]; rfl
      · intro idx hidx; rw [ite_eq_right (by omega)]
    | succ r ih =>
      intro start hrem hle acc curArr
      have hs : start.val < 5 := by omega
      obtain ⟨start1, hnext, hs1⟩ := range_next_lt start 5#usize (by simp; omega)
      obtain ⟨y, hy_eq, hy_val⟩ := usize_mul_ok 5#usize start (by have := start.hBounds; scalar_tac)
      have hy_val' : y.val = 5 * start.val := by simpa using hy_val
      obtain ⟨s1, s2, row, hs1_ok, hs2_ok, hs3_ok, hfrom, hrow_spec⟩ := copy_row_5_ok acc curArr y (by omega)
      obtain ⟨acc1, hinner, hacc1⟩ := chi_inner_spec row y (by omega) acc
      obtain ⟨out, hloop', hout⟩ := ih start1 (by omega) (by omega) acc1 row
      refine ⟨out, ?_, ?_⟩
      · unfold keccak.backends.soft.keccak_p_inline_loop0_loop3
        apply loop_step_cont (a' := ({ start := start1, «end» := 5#usize }, acc1, row))
        · dsimp only; unfold keccak.backends.soft.keccak_p_inline_loop0_loop3.body
          apply bind_step hnext
          change (do
            let y ← 5#usize * start
            let (s, back) ← lift (Array.to_slice_mut curArr)
            let s1 ← Aeneas.Std.Mono.array_index_range_from acc { start := y }
            let s2 ← Aeneas.Std.Mono.slice_index_range_to s1 { «end» := 5#usize }
            let s3 ← Aeneas.Std.Mono.slice_copy_from_slice s s2
            let array1 := back s3
            let state1 ← keccak.backends.soft.keccak_p_inline_loop0_loop3_loop0
              { start := 0#usize, «end» := 5#usize } acc array1 y
            ok (cont (({ start := start1, «end» := 5#usize } : core.ops.range.Range Std.Usize), state1, array1))) = _
          rw [hy_eq, bind_tc_ok]
          unfold Array.to_slice_mut
          simp only [lift, bind_tc_ok, hs1_ok, hs2_ok, hs3_ok, hfrom, hinner]
        · exact hloop'
      · intro idx hidx
        rw [hout idx hidx]
        by_cases hge : start.val ≤ idx / 5
        · rw [ite_eq_left hge]
          by_cases hgt : start1.val ≤ idx / 5
          · rw [ite_eq_left hgt]
            have h1 := hacc1 idx hidx
            have h2 := hacc1 ((idx % 5 + 1) % 5 + 5 * (idx / 5)) (by omega)
            have h3 := hacc1 ((idx % 5 + 2) % 5 + 5 * (idx / 5)) (by omega)
            rw [dite_eq_right (by omega)] at h1 h2 h3
            dsimp only
            rw [h1, h2, h3]
          · rw [ite_eq_right hgt, hacc1 idx hidx, dite_eq_left (by omega)]
            have hy_eq_div : idx / 5 = start.val := by omega
            have hx_eq : idx - y.val = idx % 5 := by omega
            dsimp only
            rw [hrow_spec _ (by omega), hrow_spec _ (by omega), hrow_spec _ (by omega)]
            congr 1
            · congr 1; omega
            · congr 1 <;> [congr 1; congr 1] <;> [congr 1; omega]; omega
        · rw [ite_eq_right hge, ite_eq_right (by omega), hacc1 idx hidx, dite_eq_right (by omega)]
  obtain ⟨out, hok, hspec⟩ := hloop 5 0#usize rfl (by decide) st arr
  refine ⟨out, hok, fun idx hidx => ?_⟩
  simpa using hspec idx hidx

/-! ## Part 6: Single round & full 24-round `keccak_p_inline` refinement -/

private theorem keccak_round_spec (st : Array Std.U64 25#usize)
    (iter iter1 : core.slice.iter.Iter Std.U64) (rc : Std.U64)
    (hnext : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next_1 iter = ok (some rc, iter1)) :
    ∃ st4 : Array Std.U64 25#usize,
      keccak.backends.soft.keccak_p_inline_loop0.body iter st =
        ok (cont (iter1, st4)) ∧
      stateToVcvio st4 = VCVio.Algorithms.Keccak.round (stateToVcvio st) (u64ToVcvio rc) := by
  obtain ⟨arr1, hth_c, hth_c_spec⟩ := theta_c_spec st
  obtain ⟨st1, hth_a, hth_a_spec⟩ := theta_apply_spec st arr1
  have hlast_ok := array_index_ok st1 1#usize (by decide)
  obtain ⟨st2, arr2, hrp, hrp_spec⟩ := rho_pi_spec st1 arr1
  obtain ⟨st3, hchi, hchi_spec⟩ := chi_spec st2 arr2
  have hmut0 := array_index_mut_ok st3 0#usize (by decide)
  set st4 := Std.Array.set st3 0#usize ((st3.val[0]'(by rw [st3.property]; decide)) ^^^ rc)
  refine ⟨st4, ?_, ?_⟩
  · unfold keccak.backends.soft.keccak_p_inline_loop0.body
    apply bind_step hnext
    change (do
      let array := Array.repeat 5#usize core.default.DefaultU64.default
      let iter2 ← Aeneas.Std.Mono.range_into_iter { start := 0#usize, «end» := 5#usize }
      let array1 ← keccak.backends.soft.keccak_p_inline_loop0_loop0 iter2 iter2 st array
      let state1 ← keccak.backends.soft.keccak_p_inline_loop0_loop1 iter2 iter2 st array1
      let last ← Array.index_usize state1 1#usize
      let iter3 ← Aeneas.Std.Mono.range_into_iter { start := 0#usize, «end» := 24#usize }
      let (state2, array2) ← keccak.backends.soft.keccak_p_inline_loop0_loop2 iter3 state1 array1 last
      let state3 ← keccak.backends.soft.keccak_p_inline_loop0_loop3 iter2 iter2 state2 array2
      let (i, back) ← Array.index_mut_usize state3 0#usize
      let i1 ← U64.Insts.CoreOpsBitBitXorAssignU64.bitxor_assign i rc
      ok (cont (iter1, back i1))) = _
    have hdef : core.default.DefaultU64.default = 0#u64 := rfl
    have h1v : (1#usize).val = 1 := rfl
    have h0v : (0#usize).val = 0 := rfl
    simp only [hdef, Aeneas.Std.Mono.range_into_iter, bind_tc_ok, hth_c, hth_a, hlast_ok, h1v,
      hrp, hchi, hmut0, h0v, U64.Insts.CoreOpsBitBitXorAssignU64.bitxor_assign]
    rfl
  · unfold VCVio.Algorithms.Keccak.round
    have hst1_eq : stateToVcvio st1 =
        (List.range 25).toArray.map fun i =>
          (stateToVcvio st)[i]! ^^^
          ((List.range 5).toArray.map fun x =>
            let C := (List.range 5).toArray.map fun x =>
              (stateToVcvio st)[x]! ^^^ (stateToVcvio st)[x + 5]! ^^^ (stateToVcvio st)[x + 10]! ^^^
              (stateToVcvio st)[x + 15]! ^^^ (stateToVcvio st)[x + 20]!
            C[(x + 4) % 5]! ^^^ VCVio.Algorithms.Keccak.rotl64 C[(x + 1) % 5]! 1)[i % 5]! := by
      apply _root_.Array.ext
      · simp [stateToVcvio_size]
      · intro i hi1 hi2
        have hi25 : i < 25 := by rwa [stateToVcvio_size] at hi1
        have hget : ((List.range 25).toArray.map fun k =>
            (stateToVcvio st)[k]! ^^^
            ((List.range 5).toArray.map fun x =>
              let C := (List.range 5).toArray.map fun x =>
                (stateToVcvio st)[x]! ^^^ (stateToVcvio st)[x + 5]! ^^^ (stateToVcvio st)[x + 10]! ^^^
                (stateToVcvio st)[x + 15]! ^^^ (stateToVcvio st)[x + 20]!
              C[(x + 4) % 5]! ^^^ VCVio.Algorithms.Keccak.rotl64 C[(x + 1) % 5]! 1)[k % 5]!)[i]'hi2 =
            (stateToVcvio st)[i]! ^^^
            ((List.range 5).toArray.map fun x =>
              let C := (List.range 5).toArray.map fun x =>
                (stateToVcvio st)[x]! ^^^ (stateToVcvio st)[x + 5]! ^^^ (stateToVcvio st)[x + 10]! ^^^
                (stateToVcvio st)[x + 15]! ^^^ (stateToVcvio st)[x + 20]!
              C[(x + 4) % 5]! ^^^ VCVio.Algorithms.Keccak.rotl64 C[(x + 1) % 5]! 1)[i % 5]! := by
          simp
        rw [hget, stateToVcvio_getElem! st i hi25]
        have hlhs : (stateToVcvio st1)[i]'hi1 =
            u64ToVcvio (st.val[i]'(by rw [st.property]; exact hi25)) ^^^
            u64ToVcvio (thetaD arr1 (i % 5)) := by
          simp only [stateToVcvio, List.getElem_toArray, List.getElem_map, hth_a_spec i hi25,
            u64ToVcvio_xor]
        rw [hlhs]
        unfold thetaD; rw [u64ToVcvio_xor]
        congr 1
        have hmod5 : i % 5 < 5 := Nat.mod_lt _ (by decide)
        have hD : ((List.range 5).toArray.map fun x =>
            let C := (List.range 5).toArray.map fun x =>
              (stateToVcvio st)[x]! ^^^ (stateToVcvio st)[x + 5]! ^^^ (stateToVcvio st)[x + 10]! ^^^
              (stateToVcvio st)[x + 15]! ^^^ (stateToVcvio st)[x + 20]!
            C[(x + 4) % 5]! ^^^ VCVio.Algorithms.Keccak.rotl64 C[(x + 1) % 5]! 1)[i % 5]! =
            let C := (List.range 5).toArray.map fun x =>
              (stateToVcvio st)[x]! ^^^ (stateToVcvio st)[x + 5]! ^^^ (stateToVcvio st)[x + 10]! ^^^
              (stateToVcvio st)[x + 15]! ^^^ (stateToVcvio st)[x + 20]!
            C[(i % 5 + 4) % 5]! ^^^ VCVio.Algorithms.Keccak.rotl64 C[(i % 5 + 1) % 5]! 1 := by
          rw [getElem!_pos _ _ (by simp; exact hmod5)]; simp
        rw [hD]
        have hC_eq : ∀ k (hk : k < 5),
            u64ToVcvio (arr1.val[k]'(by rw [arr1.property]; simp; exact hk)) =
            ((List.range 5).toArray.map fun x =>
              (stateToVcvio st)[x]! ^^^ (stateToVcvio st)[x + 5]! ^^^ (stateToVcvio st)[x + 10]! ^^^
              (stateToVcvio st)[x + 15]! ^^^ (stateToVcvio st)[x + 20]!)[k]! := by
          intro k hk
          rw [getElem!_pos _ _ (by simp; exact hk)]
          simp only [_root_.Array.getElem_map, List.getElem_toArray, List.getElem_range,
            hth_c_spec k hk, thetaC, u64ToVcvio_xor,
            stateToVcvio_getElem! st k (by omega), stateToVcvio_getElem! st (k + 5) (by omega),
            stateToVcvio_getElem! st (k + 10) (by omega), stateToVcvio_getElem! st (k + 15) (by omega),
            stateToVcvio_getElem! st (k + 20) (by omega)]
        dsimp only
        rw [← hC_eq _ (Nat.mod_lt _ (by decide)), ← hC_eq _ (Nat.mod_lt _ (by decide))]
        rw [u64ToVcvio_rotl _ 1 (by decide) (by decide)]
    dsimp only
    rw [← hst1_eq, ← hrp_spec]
    have hst3_eq : stateToVcvio st3 =
        (List.range 25).toArray.map fun i =>
          let x := i % 5; let y := i / 5
          (stateToVcvio st2)[i]! ^^^
            (~~~(stateToVcvio st2)[(x + 1) % 5 + 5 * y]! &&& (stateToVcvio st2)[(x + 2) % 5 + 5 * y]!) := by
      apply _root_.Array.ext
      · simp [stateToVcvio_size]
      · intro i hi1 hi2
        have hi25 : i < 25 := by rwa [stateToVcvio_size] at hi1
        rw [_root_.Array.getElem_map]
        simp only [List.getElem_toArray, List.getElem_range]
        rw [stateToVcvio_getElem! st2 i hi25,
            stateToVcvio_getElem! st2 ((i % 5 + 1) % 5 + 5 * (i / 5)) (by omega),
            stateToVcvio_getElem! st2 ((i % 5 + 2) % 5 + 5 * (i / 5)) (by omega)]
        simp only [stateToVcvio, List.getElem_toArray, List.getElem_map, hchi_spec i hi25,
          u64ToVcvio_xor, u64ToVcvio_and, u64ToVcvio_not]
    rw [← hst3_eq]
    apply _root_.Array.ext
    · simp [stateToVcvio_size]
    · intro i hi1 hi2
      have hi25 : i < 25 := by rwa [stateToVcvio_size] at hi1
      have h0v : (0#usize).val = 0 := rfl
      simp only [st4, stateToVcvio, Std.Array.set, Array.from_val, List.getElem_toArray, List.getElem_map, h0v]
      by_cases h0 : i = 0
      · subst h0
        simp [u64ToVcvio_xor]
      · rw [List.getElem_set_ne (by omega : 0 ≠ i)]
        have hne : 0 ≠ i := by omega
        simp [hne]

/-- `keccak.backends.soft.keccak_p_inline` is panic-free on all 25-lane states and refines
    `VCVio.Algorithms.Keccak.f1600`. -/
theorem keccak_p_inline_refines_vcvio (st : Array Std.U64 25#usize) :
    ∃ st' : Array Std.U64 25#usize,
      keccak.backends.soft.keccak_p_inline st = ok st' ∧
      stateToVcvio st' = VCVio.Algorithms.Keccak.f1600 (stateToVcvio st) := by
  have hloop : ∀ (rem : ℕ) (idx : ℕ), rem = 24 - idx → idx ≤ 24 →
      ∀ (cur : Array Std.U64 25#usize),
      ∃ out : Array Std.U64 25#usize,
        keccak.backends.soft.keccak_p_inline_loop0
          { slice := Array.to_slice keccak.consts.RC, i := idx } cur = ok out ∧
        stateToVcvio out =
          (List.range' idx rem).foldl
            (fun s r => VCVio.Algorithms.Keccak.round s VCVio.Algorithms.Keccak.roundConstants[r]!)
            (stateToVcvio cur) := by
    intro rem
    induction rem with
    | zero =>
      intro idx hrem hle cur
      refine ⟨cur, ?_, ?_⟩
      · unfold keccak.backends.soft.keccak_p_inline_loop0
        apply loop_step_done
        dsimp only; unfold keccak.backends.soft.keccak_p_inline_loop0.body
        have hnone : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next_1
            { slice := Array.to_slice keccak.consts.RC, i := idx } =
            ok (none, { slice := Array.to_slice keccak.consts.RC, i := idx }) := by
          simp [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next_1,
            core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next,
            Array.to_slice, Slice.from_val, keccak.consts.RC.property, show ¬ idx < 24 by omega]
        rw [hnone, bind_ok]; rfl
      · simp
    | succ r ih =>
      intro idx hrem hle cur
      have hidx : idx < 24 := by omega
      set rc := keccak.consts.RC.val[idx]'(by rw [keccak.consts.RC.property]; exact hidx)
      have hnext : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next_1
          { slice := Array.to_slice keccak.consts.RC, i := idx } =
          ok (some rc, { slice := Array.to_slice keccak.consts.RC, i := idx + 1 }) := by
        simp [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next_1,
          core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next,
          Array.to_slice, Slice.from_val, keccak.consts.RC.property, hidx, rc]
      obtain ⟨st1, hbody, hst1_vcvio⟩ := keccak_round_spec cur
        { slice := Array.to_slice keccak.consts.RC, i := idx }
        { slice := Array.to_slice keccak.consts.RC, i := idx + 1 } rc hnext
      obtain ⟨out, hloop', hout⟩ := ih (idx + 1) (by omega) (by omega) st1
      refine ⟨out, ?_, ?_⟩
      · unfold keccak.backends.soft.keccak_p_inline_loop0
        apply loop_step_cont (a' := ({ slice := Array.to_slice keccak.consts.RC, i := idx + 1 }, st1))
        · dsimp only; exact hbody
        · exact hloop'
      · rw [List.range'_succ, List.foldl_cons, hout, hst1_vcvio, rc_matches_vcvio idx hidx]
  obtain ⟨out, hloop_ok, hout⟩ := hloop 24 0 rfl (by decide) st
  refine ⟨out, ?_, ?_⟩
  · unfold keccak.backends.soft.keccak_p_inline
    apply bind_step rc_spec
    have hchunk : (Aeneas.Std.Mono.slice_last_chunk (Array.to_slice keccak.consts.RC) :
        Result (Option (Array Std.U64 24#usize))) = ok (some keccak.consts.RC) := by
      unfold Aeneas.Std.Mono.slice_last_chunk
      have hlen : (24#usize).val ≤ (Array.to_slice keccak.consts.RC).val.length := by
        simp [Array.to_slice, Slice.from_val, keccak.consts.RC.property]
      rw [dite_eq_left hlen]
      dsimp only; congr 1; congr 1
      apply Std.Array.ext
      simp [Array.to_slice, Slice.from_val, keccak.consts.RC.property]
    apply bind_step hchunk
    have hexpect : ∀ h, core.option.Option.expect (some keccak.consts.RC)
        (toStr "Number of rounds is checked above" h) = ok keccak.consts.RC := fun _ => rfl
    apply bind_step (hexpect _)
    unfold SharedArrayU6424.Insts.CoreIterTraitsCollectIntoIterator.into_iter
    rw [bind_ok]
    exact hloop_ok
  · rw [hout]
    unfold VCVio.Algorithms.Keccak.f1600
    rw [List.range_eq_range']

/-- `keccak.backends.soft.keccak_p` is panic-free and refines `VCVio.Algorithms.Keccak.f1600`. -/
theorem keccak_p_refines_vcvio (st : Array Std.U64 25#usize) :
    ∃ st' : Array Std.U64 25#usize,
      keccak.backends.soft.keccak_p st = ok st' ∧
      stateToVcvio st' = VCVio.Algorithms.Keccak.f1600 (stateToVcvio st) :=
  keccak_p_inline_refines_vcvio st


/-! ## Part 7: Pure VCVio Sponge Absorb/Pad/Squeeze Equivalence (Rate 136 & Rate 168) -/

def u8ToVcvio (b : Std.U8) : UInt8 := UInt8.ofBitVec b.bv

def listU8ToByteArray (l : List Std.U8) : ByteArray :=
  ByteArray.mk (l.map u8ToVcvio).toArray

@[simp] theorem listU8ToByteArray_size (l : List Std.U8) :
    (listU8ToByteArray l).size = l.length := by
  simp [listU8ToByteArray, ByteArray.size]

theorem listU8ToByteArray_append (l1 l2 : List Std.U8) :
    listU8ToByteArray (l1 ++ l2) = listU8ToByteArray l1 ++ listU8ToByteArray l2 := by
  apply ByteArray.ext
  simp [listU8ToByteArray]

/-- XOR a single byte into lane `pos / 8` at byte offset `pos % 8` of a 25-lane VCVio state. -/
def vcvioXorByte (s : _root_.Array UInt64) (pos : ℕ) (b : UInt8) : _root_.Array UInt64 :=
  let bv : UInt64 := b.toNat.toUInt64
  s.set! (pos / 8) (s[pos / 8]! ^^^ (bv <<< ((pos % 8) * 8).toUInt64))

/-- Read byte at position `pos` from a 25-lane VCVio state. -/
def vcvioGetByte (s : _root_.Array UInt64) (pos : ℕ) : UInt8 :=
  ((s[pos / 8]! >>> ((pos % 8) * 8).toUInt64) &&& 0xFF).toUInt8

private theorem vcvioXorByte_size (s : _root_.Array UInt64) (pos : ℕ) (b : UInt8) :
    (vcvioXorByte s pos b).size = s.size := by
  simp [vcvioXorByte]

private theorem stateToVcvio_spongeXorByte (st : Array Std.U64 25#usize) (pos : ℕ)
    (hpos : pos < 200) (b : Std.U8) :
    stateToVcvio (spongeXorByte st pos b) = vcvioXorByte (stateToVcvio st) pos (u8ToVcvio b) := by
  have hw : pos / 8 < 25 := by omega
  apply _root_.Array.ext
  · simp [stateToVcvio_size, vcvioXorByte_size]
  · intro i hi1 hi2
    have hi25 : i < 25 := by rwa [stateToVcvio_size] at hi1
    simp only [stateToVcvio, spongeXorByte, Array.from_val, List.getElem_toArray, List.getElem_map,
      List.getElem_mapIdx, vcvioXorByte]
    by_cases heq : i = pos / 8
    · subst heq
      rw [ite_eq_left rfl]
      have hsz : pos / 8 < (stateToVcvio st).size := by rw [stateToVcvio_size]; exact hw
      have hset : ((stateToVcvio st).set! (pos / 8)
          ((stateToVcvio st)[pos / 8]! ^^^ ((u8ToVcvio b).toNat.toUInt64 <<< ((pos % 8) * 8).toUInt64)))[pos / 8]'hi2 =
          (stateToVcvio st)[pos / 8]! ^^^ ((u8ToVcvio b).toNat.toUInt64 <<< ((pos % 8) * 8).toUInt64) := by
        simp [stateToVcvio, _root_.Array.set!, _root_.Array.setIfInBounds, st.property, hw]
      change u64ToVcvio ⟨(st.val[pos / 8]'(by rw [st.property]; exact hw)).bv ^^^
          BitVec.ofNat 64 (b.val <<< ((pos % 8) * 8))⟩ =
        ((stateToVcvio st).set! (pos / 8)
          ((stateToVcvio st)[pos / 8]! ^^^ ((u8ToVcvio b).toNat.toUInt64 <<< ((pos % 8) * 8).toUInt64)))[pos / 8]'hi2
      rw [hset, stateToVcvio_getElem! st (pos / 8) hw]
      apply UInt64.eq_of_toBitVec_eq
      unfold u64ToVcvio u8ToVcvio
      simp only [UInt64.toBitVec_xor, UInt64.toBitVec_shiftLeft]
      change (st.val[pos / 8]'(by rw [st.property]; exact hw)).bv ^^^ BitVec.ofNat 64 (b.val <<< ((pos % 8) * 8)) =
        (st.val[pos / 8]'(by rw [st.property]; exact hw)).bv ^^^
          ((UInt8.ofBitVec b.bv).toNat.toUInt64.toBitVec <<< (((pos % 8) * 8).toUInt64.toBitVec % 64).toNat)
      congr 1
      have hsh : ((pos % 8) * 8 : ℕ) < 64 := by omega
      have hsh_mod : (((pos % 8) * 8).toUInt64.toBitVec % 64).toNat = (pos % 8) * 8 := by
        simp [Nat.toUInt64, Nat.mod_eq_of_lt hsh]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, hsh_mod, BitVec.toNat_shiftLeft]
      have hb_lt : b.val < 256 := b.bv.isLt
      have hb_eq : (UInt8.ofBitVec b.bv).toNat = b.val := rfl
      rw [hb_eq]
      simp [Nat.toUInt64, Nat.shiftLeft_eq]
    · rw [ite_eq_right heq]
      have hne : pos / 8 ≠ i := Ne.symm heq
      change u64ToVcvio (st.val[i]'(by rw [st.property]; exact hi25)) =
        ((stateToVcvio st).set! (pos / 8) _)[i]'hi2
      simp [stateToVcvio, _root_.Array.set!, _root_.Array.setIfInBounds, hw, hne]

private theorem u8ToVcvio_spongeGetByte (st : Array Std.U64 25#usize) (pos : ℕ) (hpos : pos < 200) :
    u8ToVcvio (spongeGetByte st pos) = vcvioGetByte (stateToVcvio st) pos := by
  have hw : pos / 8 < 25 := by omega
  have hsh : ((pos % 8) * 8 : ℕ) < 64 := by omega
  have hsh_mod : (((pos % 8) * 8).toUInt64.toBitVec % 64).toNat = (pos % 8) * 8 := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt hsh]
  unfold spongeGetByte vcvioGetByte u8ToVcvio
  dsimp only
  rw [stateToVcvio_getElem! st (pos / 8) hw]
  have hgetD : st.val.getD (pos / 8) 0#u64 = st.val[pos / 8]'(by rw [st.property]; exact hw) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [st.property]; exact hw), Option.getD_some]
  rw [hgetD]
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change ((st.val[pos / 8]'(by rw [st.property]; exact hw)).val >>> ((pos % 8) * 8) % 256) % 256 = _
  rw [Nat.mod_mod]
  change _ = ((BitVec.setWidth 8 (((st.val[pos / 8]'(by rw [st.property]; exact hw)).bv >>>
    (((pos % 8) * 8).toUInt64.toBitVec % 64).toNat) &&& (0xFF : UInt64).toBitVec)).toNat)
  rw [hsh_mod, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight]
  have hff : (0xFF : UInt64).toBitVec.toNat = 255 := by decide
  rw [hff, Nat.and_two_pow_sub_one_eq_mod _ 8]
  simp

/-- Pure VCVio streaming absorb state: processes bytes one by one, permuting with `f1600`
    whenever `pos + 1 = rate`. -/
def vcvioStreamAbsorb (rate : ℕ) :
    ℕ → _root_.Array UInt64 → List UInt8 → ℕ × _root_.Array UInt64
  | pos, s, [] => (pos, s)
  | pos, s, b :: bs =>
    let s1 := vcvioXorByte s pos b
    if pos + 1 = rate then vcvioStreamAbsorb rate 0 (VCVio.Algorithms.Keccak.f1600 s1) bs
    else vcvioStreamAbsorb rate (pos + 1) s1 bs

private theorem vcvioStreamAbsorb_append (rate : ℕ) (pos : ℕ) (s : _root_.Array UInt64)
    (l1 l2 : List UInt8) :
    vcvioStreamAbsorb rate pos s (l1 ++ l2) =
      let (pos1, s1) := vcvioStreamAbsorb rate pos s l1
      vcvioStreamAbsorb rate pos1 s1 l2 := by
  induction l1 generalizing pos s with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, vcvioStreamAbsorb]
    split_ifs <;> exact ih _ _

private theorem vcvioStreamAbsorb_pos (rate : ℕ) (hrate : 0 < rate) (pos : ℕ) (hpos : pos < rate)
    (s : _root_.Array UInt64) (l : List UInt8) :
    (vcvioStreamAbsorb rate pos s l).1 = (pos + l.length) % rate := by
  induction l generalizing pos s with
  | nil => simp [vcvioStreamAbsorb, Nat.mod_eq_of_lt hpos]
  | cons b bs ih =>
    simp only [vcvioStreamAbsorb, List.length_cons]
    split_ifs with h
    · rw [ih 0 hrate, Nat.zero_add]
      have : pos + (bs.length + 1) = rate + bs.length := by omega
      rw [this, Nat.add_mod_left]
    · rw [ih (pos + 1) (by omega)]
      congr 1; omega

private theorem vcvioStreamAbsorb_size (rate : ℕ) (pos : ℕ) (s : _root_.Array UInt64)
    (hs : s.size = 25) (l : List UInt8) :
    (vcvioStreamAbsorb rate pos s l).2.size = 25 := by
  induction l generalizing pos s with
  | nil => exact hs
  | cons b bs ih =>
    simp only [vcvioStreamAbsorb]
    have hs1 : (vcvioXorByte s pos b).size = 25 := by rw [vcvioXorByte_size, hs]
    split_ifs
    · apply ih
      have : (VCVio.Algorithms.Keccak.f1600 (vcvioXorByte s pos b)).size = 25 := by
        rw [VCVio.Algorithms.Keccak.f1600_eq_toArray_keccakF]; rfl
      exact this
    · exact ih _ _ hs1

/-- Absorbing `rate` bytes starting at `pos = 0` equals XORing all `rate` bytes then applying `f1600`. -/
private theorem vcvioStreamAbsorb_block (rate : ℕ) (hrate : 0 < rate)
    (s : _root_.Array UInt64) (block : List UInt8) (hlen : block.length = rate) :
    vcvioStreamAbsorb rate 0 s block =
      (0, VCVio.Algorithms.Keccak.f1600
        ((List.range rate).foldl (fun acc i => vcvioXorByte acc i block[i]!) s)) := by
  suffices h : ∀ (k : ℕ) (hk : k ≤ rate) (s0 : _root_.Array UInt64),
      vcvioStreamAbsorb rate k s0 (block.drop k) =
        if k = rate then (k, s0)
        else (0, VCVio.Algorithms.Keccak.f1600
          ((List.range' k (rate - k)).foldl (fun acc i => vcvioXorByte acc i block[i]!) s0)) by
    have h0 := h 0 (Nat.zero_le _) s
    simp only [List.drop_zero, Nat.sub_zero, ← List.range_eq_range'] at h0
    rw [h0, ite_eq_right (Nat.ne_of_lt hrate)]
  intro k hk s0
  obtain ⟨rem, hrem⟩ : ∃ rem, rem = rate - k := ⟨rate - k, rfl⟩
  induction rem generalizing k s0 with
  | zero =>
    have hkeq : k = rate := by omega
    subst hkeq
    rw [List.drop_eq_nil_of_le (by omega), ite_eq_left rfl]; rfl
  | succ r ih =>
    have hlt : k < rate := by omega
    rw [ite_eq_right (by omega)]
    have hdrop : block.drop k = block[k]'(by omega) :: block.drop (k + 1) :=
      List.drop_eq_getElem_cons (by omega)
    rw [hdrop, vcvioStreamAbsorb]
    have hget : block[k]! = block[k]'(by omega) := by
      rw [getElem!_pos block k (by omega)]
    rw [← hrem, List.range'_succ, List.foldl_cons, hget]
    by_cases hlast : k + 1 = rate
    · rw [ite_eq_left hlast]
      have hnil : block.drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
      have hr0 : r = 0 := by omega
      rw [hnil, hr0]; rfl
    · rw [ite_eq_right hlast]
      have := ih (k + 1) (by omega) (vcvioXorByte s0 k (block[k]'(by omega))) (by omega)
      rw [ite_eq_right hlast] at this
      have hsub : rate - (k + 1) = r := by omega
      simpa [hsub] using this

/-- Full-blocks equivalence: `vcvioStreamAbsorb` on a `padTotal`-padded input equals
    `VCVio.Algorithms.Keccak.absorb`. -/
private theorem vcvioStreamAbsorb_eq_vcvio_absorb (input : ByteArray) (rate : ℕ) (hrate : 0 < rate)
    (padByte : UInt8) :
    let padTotal := rate - input.size % rate
    let padBytes : List UInt8 :=
      if padTotal = 1 then [padByte ||| 0x80]
      else padByte :: (List.replicate (padTotal - 2) 0 ++ [0x80])
    (vcvioStreamAbsorb rate 0 (_root_.Array.replicate 25 0) (input.data.toList ++ padBytes)).2 =
      VCVio.Algorithms.Keccak.absorb input rate padByte := by
  intro padTotal padBytes
  set padded : ByteArray := input ++ ByteArray.mk padBytes.toArray
  have hpadded_list : padded.data.toList = input.data.toList ++ padBytes := by
    simp [padded]
  have hpad_len : padBytes.length = padTotal := by
    simp only [padBytes]
    split_ifs with h1
    · simp [h1]
    · have hge : 2 ≤ padTotal := by
        have := Nat.mod_lt input.size hrate
        omega
      simp; omega
  have hpadded_size : padded.size = input.size + padTotal := by
    change padded.data.size = _
    rw [← Array.length_toList, hpadded_list, List.length_append, Array.length_toList, hpad_len]
    rfl
  have hdiv : padded.size % rate = 0 := by
    rw [hpadded_size]
    have hlt := Nat.mod_lt input.size hrate
    have h1 : input.size + (rate - input.size % rate) = (input.size / rate + 1) * rate := by
      have := Nat.div_add_mod input.size rate
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (input.size / rate) rate]
      omega
    rw [h1, Nat.mul_mod_left]
  set nBlocks := padded.size / rate
  have hps_eq : padded.size = nBlocks * rate := by
    have := Nat.div_add_mod padded.size rate
    rw [hdiv, Nat.add_zero, Nat.mul_comm] at this
    exact this.symm
  have htotal : padded.data.toList.length = nBlocks * rate := by
    rw [Array.length_toList]; exact hps_eq
  rw [← hpadded_list]
  have hforIn_fold : ∀ {α β : Type} (l : List α) (init : β) (f : α → β → β),
      (forIn (m := Id) l init (fun a b => pure (ForInStep.yield (f a b)))).run =
        l.foldl (fun b a => f a b) init := by
    intro α β l
    induction l with
    | nil => intro init f; rfl
    | cons x xs ih =>
      intro init f
      simp only [List.forIn_cons, Pure.pure, Bind.bind, Id.run]
      exact ih (f x init) f
  have habsorb_fold : VCVio.Algorithms.Keccak.absorb input rate padByte =
      (List.range nBlocks).foldl
        (fun s b => VCVio.Algorithms.Keccak.f1600
          ((List.range rate).foldl (fun acc i => vcvioXorByte acc i padded[b * rate + i]!) s))
        (_root_.Array.replicate 25 0) := by
    unfold VCVio.Algorithms.Keccak.absorb
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range']
    have hinner : ∀ (b : ℕ) (s : _root_.Array UInt64),
        (forIn (m := Id) (List.range rate) s (fun i __s =>
          pure (ForInStep.yield (vcvioXorByte __s i padded[b * rate + i]!)))).run =
        (List.range rate).foldl (fun acc i => vcvioXorByte acc i padded[b * rate + i]!) s :=
      fun b s => hforIn_fold (List.range rate) s (fun i acc => vcvioXorByte acc i padded[b * rate + i]!)
    change (forIn (m := Id) (List.range nBlocks) (_root_.Array.replicate 25 0) (fun b __s =>
      pure (ForInStep.yield (VCVio.Algorithms.Keccak.f1600
        (forIn (m := Id) (List.range rate) __s (fun i __s =>
          pure (ForInStep.yield (vcvioXorByte __s i padded[b * rate + i]!)))).run)))).run = _
    simp only [hinner]
    exact hforIn_fold (List.range nBlocks) (_root_.Array.replicate 25 0)
      (fun b s => VCVio.Algorithms.Keccak.f1600
        ((List.range rate).foldl (fun acc i => vcvioXorByte acc i padded[b * rate + i]!) s))
  rw [habsorb_fold]
  suffices hblocks : ∀ (k : ℕ) (hk : k ≤ nBlocks) (s0 : _root_.Array UInt64),
      vcvioStreamAbsorb rate 0 s0 (padded.data.toList.drop (k * rate)) =
        (0, (List.range' k (nBlocks - k)).foldl
          (fun s b => VCVio.Algorithms.Keccak.f1600
            ((List.range rate).foldl (fun acc i => vcvioXorByte acc i padded[b * rate + i]!) s)) s0) by
    have h0 := hblocks 0 (Nat.zero_le _) (_root_.Array.replicate 25 0)
    simp only [Nat.zero_mul, List.drop_zero, Nat.sub_zero, ← List.range_eq_range'] at h0
    exact congrArg Prod.snd h0
  intro k hk s0
  obtain ⟨rem, hrem⟩ : ∃ rem, rem = nBlocks - k := ⟨nBlocks - k, rfl⟩
  induction rem generalizing k s0 with
  | zero =>
    have hkeq : k = nBlocks := by omega
    subst hkeq
    rw [List.drop_eq_nil_of_le (by omega), Nat.sub_self]; rfl
  | succ r ih =>
    have hlt : k < nBlocks := by omega
    set blk := (padded.data.toList.drop (k * rate)).take rate
    have hsplit : padded.data.toList.drop (k * rate) = blk ++ padded.data.toList.drop ((k + 1) * rate) := by
      have h1 : (k + 1) * rate = k * rate + rate := by ring
      have h2 : padded.data.toList.drop ((k + 1) * rate) = (padded.data.toList.drop (k * rate)).drop rate := by
        rw [h1, List.drop_drop, Nat.add_comm]
      rw [h2]
      exact (List.take_append_drop rate (padded.data.toList.drop (k * rate))).symm
    have hblk_len : blk.length = rate := by
      simp only [blk, List.length_take, List.length_drop, htotal]
      have hle : rate ≤ nBlocks * rate - k * rate := by
        have h1 : (k + 1) * rate ≤ nBlocks * rate := Nat.mul_le_mul_right rate (by omega)
        have h2 : (k + 1) * rate = k * rate + rate := by ring
        omega
      exact Nat.min_eq_left hle
    rw [hsplit, vcvioStreamAbsorb_append, vcvioStreamAbsorb_block rate hrate s0 blk hblk_len]
    dsimp only
    have hblk_eq : ∀ i, i < rate → blk[i]! = padded[k * rate + i]! := by
      intro i hi
      have hi_blk : i < blk.length := by omega
      have hi_pad : k * rate + i < padded.size := by
        have h1 : (k + 1) * rate ≤ nBlocks * rate := Nat.mul_le_mul_right rate (by omega)
        have h2 : (k + 1) * rate = k * rate + rate := by ring
        omega
      rw [getElem!_pos blk i hi_blk, getElem!_pos padded (k * rate + i) hi_pad]
      simp [blk]; rfl
    have hfold_eq : ∀ (l : List ℕ) (acc0 : _root_.Array UInt64),
        (∀ x ∈ l, x < rate) →
        l.foldl (fun acc i => vcvioXorByte acc i blk[i]!) acc0 =
        l.foldl (fun acc i => vcvioXorByte acc i padded[k * rate + i]!) acc0 := by
      intro l
      induction l with
      | nil => intros; rfl
      | cons x xs ih_l =>
        intro acc0 hmem
        simp only [List.foldl_cons, hblk_eq x (hmem x (List.mem_cons_self))]
        exact ih_l _ (fun y hy => hmem y (List.mem_cons_of_mem _ hy))
    rw [hfold_eq (List.range rate) s0 (fun x hx => List.mem_range.mp hx)]
    rw [← hrem, List.range'_succ, List.foldl_cons]
    have hsub : nBlocks - (k + 1) = r := by omega
    simpa [hsub] using ih (k + 1) (by omega) _ (by omega)

/-- XORing `0x00` is a no-op on `vcvioXorByte`. -/
private theorem vcvioXorByte_zero (s : _root_.Array UInt64) (pos : ℕ) (hpos : pos < 200) (hs : s.size = 25) :
    vcvioXorByte s pos 0 = s := by
  have hw : pos / 8 < 25 := by omega
  apply _root_.Array.ext
  · simp [vcvioXorByte_size]
  · intro i hi1 hi2
    simp only [vcvioXorByte, _root_.Array.set!, _root_.Array.setIfInBounds]
    have hsz : pos / 8 < s.size := by omega
    by_cases heq : pos / 8 = i
    · subst heq; simp [hsz]
    · simp only [hsz, ↓reduceDIte]
      rw [_root_.Array.getElem_set_ne hsz hi2 heq]

/-- XORing `padByte` at `pos` and `0x80` at `rate - 1` equals `vcvioStreamAbsorb` on `padBytes`. -/
private theorem vcvioPad_eq_streamAbsorb (rate : ℕ) (hrate : 0 < rate) (hrate200 : rate ≤ 200)
    (pos : ℕ) (hpos : pos < rate) (s : _root_.Array UInt64) (hs : s.size = 25)
    (padByte : UInt8) (hdisj : padByte &&& 0x80 = 0) :
    let padTotal := rate - pos
    let padBytes : List UInt8 :=
      if padTotal = 1 then [padByte ||| 0x80]
      else padByte :: (List.replicate (padTotal - 2) 0 ++ [0x80])
    VCVio.Algorithms.Keccak.f1600 (vcvioXorByte (vcvioXorByte s pos padByte) (rate - 1) 0x80) =
      (vcvioStreamAbsorb rate pos s padBytes).2 := by
  intro padTotal padBytes
  have hzeros : ∀ (k n : ℕ) (hk : k + n < rate) (s0 : _root_.Array UInt64), s0.size = 25 →
      vcvioStreamAbsorb rate k s0 (List.replicate n 0) = (k + n, s0) := by
    intro k n
    induction n generalizing k with
    | zero => intro _ s0 _; simp [vcvioStreamAbsorb]
    | succ m ih =>
      intro hk s0 hs0
      simp only [List.replicate_succ, vcvioStreamAbsorb]
      rw [vcvioXorByte_zero s0 k (by omega) hs0, ite_eq_right (by omega)]
      simpa [Nat.add_assoc, Nat.add_comm 1 m] using ih (k + 1) (by omega) s0 hs0
  by_cases h1 : padTotal = 1
  · have hpos_eq : pos = rate - 1 := by omega
    simp only [padBytes, h1, ↓reduceIte, vcvioStreamAbsorb, show pos + 1 = rate by omega]
    congr 1
    -- Show vcvioXorByte (vcvioXorByte s pos padByte) pos 0x80 = vcvioXorByte s pos (padByte ||| 0x80)
    subst hpos_eq
    have hw : (rate - 1) / 8 < 25 := by omega
    have hsz : (rate - 1) / 8 < s.size := by omega
    apply _root_.Array.ext
    · simp [vcvioXorByte_size]
    · intro i hi1 hi2
      simp only [vcvioXorByte, _root_.Array.set!, _root_.Array.setIfInBounds]
      by_cases heq : (rate - 1) / 8 = i
      · subst heq
        simp only [hsz, ↓reduceDIte, _root_.Array.size_set, _root_.Array.getElem_set_self]
        rw [getElem!_pos _ _ (by simp [hsz]), _root_.Array.getElem_set_self, getElem!_pos s ((rate - 1) / 8) hsz]
        apply UInt64.eq_of_toBitVec_eq
        simp only [UInt64.toBitVec_xor, UInt64.toBitVec_shiftLeft]
        rw [BitVec.xor_assoc]
        congr 1
        have hxor_or : ((padByte.toNat.toUInt64).toBitVec ^^^ (0x80 : UInt8).toNat.toUInt64.toBitVec) =
            ((padByte ||| 0x80).toNat.toUInt64).toBitVec := by
          have : padByte ^^^ 0x80 = padByte ||| 0x80 := by
            apply UInt8.eq_of_toBitVec_eq
            apply BitVec.eq_of_getLsbD_eq; intro j hj
            have hd := congrArg (fun x : UInt8 => x.toBitVec.getLsbD j) hdisj
            simp only [UInt8.toBitVec_and, BitVec.getLsbD_and] at hd
            simp only [UInt8.toBitVec_xor, UInt8.toBitVec_or, BitVec.getLsbD_xor, BitVec.getLsbD_or]
            cases hpb : padByte.toBitVec.getLsbD j <;> cases h80 : (0x80 : UInt8).toBitVec.getLsbD j <;> simp_all
          rw [← this]
          apply BitVec.eq_of_toNat_eq
          have h1 : padByte.toNat < 256 := padByte.toBitVec.isLt
          have h2 : (padByte ^^^ 0x80).toNat = padByte.toNat ^^^ 0x80 := by
            change (padByte.toBitVec ^^^ (0x80 : UInt8).toBitVec).toNat = _
            rw [BitVec.toNat_xor]; rfl
          have hxor_lt : padByte.toNat ^^^ 128 < 2 ^ 64 :=
            lt_trans (Nat.xor_lt_two_pow (by omega : padByte.toNat < 2 ^ 8) (by decide : 128 < 2 ^ 8)) (by decide)
          rw [h2, BitVec.toNat_xor]
          simp [Nat.toUInt64]
        change (padByte.toNat.toUInt64.toBitVec <<< (((rate - 1) % 8 * 8).toUInt64.toBitVec % 64).toNat) ^^^
          ((0x80 : UInt8).toNat.toUInt64.toBitVec <<< (((rate - 1) % 8 * 8).toUInt64.toBitVec % 64).toNat) =
          ((padByte ||| 0x80).toNat.toUInt64.toBitVec <<< (((rate - 1) % 8 * 8).toUInt64.toBitVec % 64).toNat)
        rw [← BitVec.shiftLeft_xor_distrib, hxor_or]
      · have hisz : i < s.size := by rw [vcvioXorByte_size, vcvioXorByte_size] at hi1; exact hi1
        simp only [hsz, ↓reduceDIte, _root_.Array.size_set]
        rw [_root_.Array.getElem_set_ne (by simp [hsz]) (by simp [hisz]) heq,
            _root_.Array.getElem_set_ne hsz hisz heq,
            _root_.Array.getElem_set_ne hsz hisz heq]
  · have hge2 : 2 ≤ padTotal := by omega
    simp only [padBytes, h1, ↓reduceIte, vcvioStreamAbsorb]
    rw [ite_eq_right (by omega), vcvioStreamAbsorb_append]
    have hs1 : (vcvioXorByte s pos padByte).size = 25 := by rw [vcvioXorByte_size, hs]
    rw [hzeros (pos + 1) (padTotal - 2) (by omega) _ hs1]
    dsimp only
    have hend : pos + 1 + (padTotal - 2) = rate - 1 := by omega
    rw [hend, vcvioStreamAbsorb, ite_eq_left (by omega)]
    rfl

/-! ## Part 8: Extracted `spongeAbsorbAux` / `spongeAbsorbAux168` & `pad` Refinement -/

private theorem spongeAbsorbAux_refines (pos : ℕ) (hpos : pos < 136)
    (st : Array Std.U64 25#usize) (bs : List Std.U8) :
    ∃ (cur' : sponge_cursor.SpongeCursor) (st' : Array Std.U64 25#usize),
      spongeAbsorbAux keccak.backends.soft.keccak_p pos st bs = ok (cur', st') ∧
      (cur'.pos, stateToVcvio st') =
        vcvioStreamAbsorb 136 pos (stateToVcvio st) (bs.map u8ToVcvio) := by
  induction bs generalizing pos st with
  | nil =>
    exact ⟨{ pos := pos }, st, rfl, rfl⟩
  | cons b rest ih =>
    unfold spongeAbsorbAux
    dsimp only
    have hxor := stateToVcvio_spongeXorByte st pos (by omega) b
    by_cases h136 : pos + 1 = 136
    · rw [ite_eq_left h136]
      obtain ⟨st2, hperm, hperm_vcvio⟩ := keccak_p_refines_vcvio (spongeXorByte st pos b)
      obtain ⟨cur', st', hrec, hrec_vcvio⟩ := ih 0 (by decide) st2
      refine ⟨cur', st', ?_, ?_⟩
      · apply bind_step hperm; exact hrec
      · rw [hrec_vcvio, hperm_vcvio, hxor]
        simp [vcvioStreamAbsorb, h136]
    · rw [ite_eq_right h136]
      obtain ⟨cur', st', hrec, hrec_vcvio⟩ := ih (pos + 1) (by omega) (spongeXorByte st pos b)
      refine ⟨cur', st', hrec, ?_⟩
      rw [hrec_vcvio, hxor]
      simp [vcvioStreamAbsorb, h136]

private theorem spongeAbsorbAux168_refines (pos : ℕ) (hpos : pos < 168)
    (st : Array Std.U64 25#usize) (bs : List Std.U8) :
    ∃ (cur' : sponge_cursor.SpongeCursor_1) (st' : Array Std.U64 25#usize),
      spongeAbsorbAux168 keccak.backends.soft.keccak_p pos st bs = ok (cur', st') ∧
      (cur'.pos, stateToVcvio st') =
        vcvioStreamAbsorb 168 pos (stateToVcvio st) (bs.map u8ToVcvio) := by
  induction bs generalizing pos st with
  | nil =>
    exact ⟨{ pos := pos }, st, rfl, rfl⟩
  | cons b rest ih =>
    unfold spongeAbsorbAux168
    dsimp only
    have hxor := stateToVcvio_spongeXorByte st pos (by omega) b
    by_cases h168 : pos + 1 = 168
    · rw [ite_eq_left h168]
      obtain ⟨st2, hperm, hperm_vcvio⟩ := keccak_p_refines_vcvio (spongeXorByte st pos b)
      obtain ⟨cur', st', hrec, hrec_vcvio⟩ := ih 0 (by decide) st2
      refine ⟨cur', st', ?_, ?_⟩
      · apply bind_step hperm; exact hrec
      · rw [hrec_vcvio, hperm_vcvio, hxor]
        simp [vcvioStreamAbsorb, h168]
    · rw [ite_eq_right h168]
      obtain ⟨cur', st', hrec, hrec_vcvio⟩ := ih (pos + 1) (by omega) (spongeXorByte st pos b)
      refine ⟨cur', st', hrec, ?_⟩
      rw [hrec_vcvio, hxor]
      simp [vcvioStreamAbsorb, h168]

private theorem shake136_pad_refines (self : shake.Shake) (hpos : self.cursor.pos < 136) :
    ∃ self1 : shake.Shake,
      shake.Shake136.pad self = ok self1 ∧
      stateToVcvio self1.state =
        vcvioXorByte (vcvioXorByte (stateToVcvio self.state) self.cursor.pos 0x1f) 135 0x80 := by
  have hpos_lt : self.cursor.pos < 2 ^ UScalarTy.Usize.numBits := by
    have := (0#usize).hBounds; scalar_tac
  set posU : Std.Usize := ⟨BitVec.ofNat UScalarTy.Usize.numBits self.cursor.pos⟩
  have hpos_val : posU.val = self.cursor.pos := by
    change (BitVec.ofNat UScalarTy.Usize.numBits self.cursor.pos).toNat = self.cursor.pos
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpos_lt]
  set wU : Std.Usize := ⟨BitVec.ofNat UScalarTy.Usize.numBits (self.cursor.pos / 8)⟩
  set bU : Std.Usize := ⟨BitVec.ofNat UScalarTy.Usize.numBits (self.cursor.pos % 8)⟩
  have hwU_val : wU.val = self.cursor.pos / 8 := by
    change (BitVec.ofNat UScalarTy.Usize.numBits (self.cursor.pos / 8)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hbU_val : bU.val = self.cursor.pos % 8 := by
    change (BitVec.ofNat UScalarTy.Usize.numBits (self.cursor.pos % 8)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hw_ok : (posU / 8#usize : Result Std.Usize) = ok wU := by
    change UScalar.div posU 8#usize = ok wU
    unfold UScalar.div; rw [ite_eq_left (by decide)]
    congr 1; apply UScalar.eq_of_val_eq
    have hdiv_nat : (BitVec.udiv posU.bv (8#usize).bv).toNat = posU.bv.toNat / (8#usize).bv.toNat :=
      BitVec.toNat_udiv
    change (BitVec.udiv posU.bv (8#usize).bv).toNat = wU.val
    rw [hdiv_nat, hwU_val]; exact congrArg (· / 8) hpos_val
  have hb_ok : (posU % 8#usize : Result Std.Usize) = ok bU := by
    change UScalar.rem posU 8#usize = ok bU
    unfold UScalar.rem; rw [ite_eq_left (by decide)]
    congr 1; apply UScalar.eq_of_val_eq
    have hmod_nat : (BitVec.umod posU.bv (8#usize).bv).toNat = posU.bv.toNat % (8#usize).bv.toNat :=
      BitVec.toNat_umod
    change (BitVec.umod posU.bv (8#usize).bv).toNat = bU.val
    rw [hmod_nat, hbU_val]; exact congrArg (· % 8) hpos_val
  obtain ⟨shU, hsh_eq, hsh_val⟩ := usize_mul_ok 8#usize bU (by have := bU.hBounds; scalar_tac)
  have hsh_val' : shU.val = 8 * (self.cursor.pos % 8) := by simp [hbU_val] at hsh_val; exact hsh_val
  have hpad_sh : (31#u64 <<< shU : Result Std.U64) = ok ⟨(31#u64).bv <<< shU.val⟩ := by
    change UScalar.shiftLeft 31#u64 shU = _
    unfold UScalar.shiftLeft; rw [ite_eq_left (by simp [hsh_val']; omega)]; rfl
  have hidx1 := array_index_ok self.state wU (by simp [hwU_val]; omega)
  have hmut1 := array_index_mut_ok self.state wU (by simp [hwU_val]; omega)
  have h1sh : (1#u64 <<< 63#i32 : Result Std.U64) = ok ⟨(1#u64).bv <<< 63⟩ := by
    change UScalar.shiftLeft_IScalar 1#u64 63#i32 = _
    unfold UScalar.shiftLeft_IScalar; rw [ite_eq_left (by decide)]; rfl
  have h136_div : (136#usize / 8#usize : Result Std.Usize) = ok 17#usize := by
    change UScalar.div 136#usize 8#usize = _; unfold UScalar.div; rw [ite_eq_left (by decide)]
    congr 1
  have h17_sub : (17#usize - 1#usize : Result Std.Usize) = ok 16#usize := by
    change UScalar.sub 17#usize 1#usize = _; unfold UScalar.sub; rw [ite_eq_right (by decide)]
    congr 1; apply UScalar.eq_of_val_eq
    change (BitVec.ofNat UScalarTy.Usize.numBits 16).toNat = 16
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (0#usize).hBounds; scalar_tac)]
  set padWord : Std.U64 := ⟨(31#u64).bv <<< shU.val⟩
  set a := Std.Array.set self.state wU ((self.state.val[wU.val]'(by rw [self.state.property]; simp [hwU_val]; omega)) ^^^ padWord)
  have hidx2 := array_index_ok a 16#usize (by decide)
  have hmut2 := array_index_mut_ok a 16#usize (by decide)
  set a1 := Std.Array.set a 16#usize ((a.val[16]'(by rw [a.property]; decide)) ^^^ ⟨(1#u64).bv <<< 63⟩)
  refine ⟨{ self with state := a1 }, ?_, ?_⟩
  · unfold shake.Shake136.pad sponge_cursor.SpongeCursor136.pos
    have hfrom : core.convert.num.FromU64U8.from shake.pad.SHAKE_PAD = 31#u64 := by
      unfold shake.pad.SHAKE_PAD; rfl
    apply bind_step (show ok posU = ok posU from rfl)
    apply bind_step hw_ok
    apply bind_step hb_ok
    rw [hfrom]; simp only [lift, bind_ok]
    apply bind_step hsh_eq
    apply bind_step hpad_sh
    apply bind_step hidx1
    apply bind_step hmut1
    apply bind_step h1sh
    apply bind_step h136_div
    apply bind_step h17_sub
    have h16v : (16#usize).val = 16 := rfl
    apply bind_step hidx2
    apply bind_step hmut2
    rfl
  · have ha_eq : stateToVcvio a = vcvioXorByte (stateToVcvio self.state) self.cursor.pos 0x1f := by
      have ha_sponge : a = spongeXorByte self.state self.cursor.pos 31#u8 := by
        apply Std.Array.ext
        apply List.ext_getElem
        · simp [a, Std.Array.set, spongeXorByte, Array.from_val, self.state.property]
        · intro i hi1 hi2
          simp only [a, Std.Array.set, spongeXorByte, Array.from_val, List.getElem_mapIdx, hwU_val]
          by_cases heq : i = self.cursor.pos / 8
          · subst heq
            rw [List.getElem_set_self, ite_eq_left rfl]
            apply UScalar.eq_of_val_eq
            have hlt25 : self.cursor.pos / 8 < self.state.val.length := by rw [self.state.property]; simp; omega
            change ((self.state.val[self.cursor.pos / 8]'hlt25).bv ^^^ padWord.bv).toNat =
              ((self.state.val[self.cursor.pos / 8]'hlt25).bv ^^^
                BitVec.ofNat 64 ((31#u8).val <<< (self.cursor.pos % 8 * 8))).toNat
            congr 2
            apply BitVec.eq_of_toNat_eq
            change ((31#u64).bv <<< shU.val).toNat = ((31#u8).val <<< (self.cursor.pos % 8 * 8)) % 2 ^ 64
            rw [BitVec.toNat_shiftLeft, hsh_val']
            have hcomm : 8 * (self.cursor.pos % 8) = (self.cursor.pos % 8) * 8 := Nat.mul_comm _ _
            rw [hcomm]; rfl
          · rw [List.getElem_set_ne (Ne.symm heq), ite_eq_right heq]
      rw [ha_sponge, stateToVcvio_spongeXorByte self.state self.cursor.pos (by omega) 31#u8]; rfl
    have ha1_sponge : a1 = spongeXorByte a 135 128#u8 := by
      apply Std.Array.ext
      apply List.ext_getElem
      · simp [a1, Std.Array.set, spongeXorByte, Array.from_val, a.property]
      · intro i hi1 hi2
        have h16v : (16#usize).val = 16 := rfl
        simp only [a1, Std.Array.set, spongeXorByte, Array.from_val, List.getElem_mapIdx, h16v]
        by_cases heq : i = 16
        · subst heq
          rw [List.getElem_set_self, ite_eq_left rfl]
          have hbit : ((1#u64).bv <<< 63 : BitVec 64) = BitVec.ofNat 64 ((128#u8).val <<< 56) := by decide
          exact congrArg (fun x : BitVec 64 => (⟨(a.val[16]'(by rw [a.property]; decide)).bv ^^^ x⟩ : Std.U64)) hbit
        · rw [List.getElem_set_ne (Ne.symm heq), ite_eq_right heq]
    rw [ha1_sponge, stateToVcvio_spongeXorByte a 135 (by decide) 128#u8, ha_eq]; rfl

private theorem shake168_pad_refines (self : shake.Shake_1) (hpos : self.cursor.pos < 168) :
    ∃ self1 : shake.Shake_1,
      shake.Shake_1168.pad self = ok self1 ∧
      stateToVcvio self1.state =
        vcvioXorByte (vcvioXorByte (stateToVcvio self.state) self.cursor.pos 0x1f) 167 0x80 := by
  have hpos_lt : self.cursor.pos < 2 ^ UScalarTy.Usize.numBits := by
    have := (0#usize).hBounds; scalar_tac
  set posU : Std.Usize := ⟨BitVec.ofNat UScalarTy.Usize.numBits self.cursor.pos⟩
  have hpos_val : posU.val = self.cursor.pos := by
    change (BitVec.ofNat UScalarTy.Usize.numBits self.cursor.pos).toNat = self.cursor.pos
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpos_lt]
  set wU : Std.Usize := ⟨BitVec.ofNat UScalarTy.Usize.numBits (self.cursor.pos / 8)⟩
  set bU : Std.Usize := ⟨BitVec.ofNat UScalarTy.Usize.numBits (self.cursor.pos % 8)⟩
  have hwU_val : wU.val = self.cursor.pos / 8 := by
    change (BitVec.ofNat UScalarTy.Usize.numBits (self.cursor.pos / 8)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hbU_val : bU.val = self.cursor.pos % 8 := by
    change (BitVec.ofNat UScalarTy.Usize.numBits (self.cursor.pos % 8)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hw_ok : (posU / 8#usize : Result Std.Usize) = ok wU := by
    change UScalar.div posU 8#usize = ok wU
    unfold UScalar.div; rw [ite_eq_left (by decide)]
    congr 1; apply UScalar.eq_of_val_eq
    have hdiv_nat : (BitVec.udiv posU.bv (8#usize).bv).toNat = posU.bv.toNat / (8#usize).bv.toNat :=
      BitVec.toNat_udiv
    change (BitVec.udiv posU.bv (8#usize).bv).toNat = wU.val
    rw [hdiv_nat, hwU_val]; exact congrArg (· / 8) hpos_val
  have hb_ok : (posU % 8#usize : Result Std.Usize) = ok bU := by
    change UScalar.rem posU 8#usize = ok bU
    unfold UScalar.rem; rw [ite_eq_left (by decide)]
    congr 1; apply UScalar.eq_of_val_eq
    have hmod_nat : (BitVec.umod posU.bv (8#usize).bv).toNat = posU.bv.toNat % (8#usize).bv.toNat :=
      BitVec.toNat_umod
    change (BitVec.umod posU.bv (8#usize).bv).toNat = bU.val
    rw [hmod_nat, hbU_val]; exact congrArg (· % 8) hpos_val
  obtain ⟨shU, hsh_eq, hsh_val⟩ := usize_mul_ok 8#usize bU (by have := bU.hBounds; scalar_tac)
  have hsh_val' : shU.val = 8 * (self.cursor.pos % 8) := by simp [hbU_val] at hsh_val; exact hsh_val
  have hpad_sh : (31#u64 <<< shU : Result Std.U64) = ok ⟨(31#u64).bv <<< shU.val⟩ := by
    change UScalar.shiftLeft 31#u64 shU = _
    unfold UScalar.shiftLeft; rw [ite_eq_left (by simp [hsh_val']; omega)]; rfl
  have hidx1 := array_index_ok self.state wU (by simp [hwU_val]; omega)
  have hmut1 := array_index_mut_ok self.state wU (by simp [hwU_val]; omega)
  have h1sh : (1#u64 <<< 63#i32 : Result Std.U64) = ok ⟨(1#u64).bv <<< 63⟩ := by
    change UScalar.shiftLeft_IScalar 1#u64 63#i32 = _
    unfold UScalar.shiftLeft_IScalar; rw [ite_eq_left (by decide)]; rfl
  have h168_div : (168#usize / 8#usize : Result Std.Usize) = ok 21#usize := by
    change UScalar.div 168#usize 8#usize = _; unfold UScalar.div; rw [ite_eq_left (by decide)]
    congr 1
  have h21_sub : (21#usize - 1#usize : Result Std.Usize) = ok 20#usize := by
    change UScalar.sub 21#usize 1#usize = _; unfold UScalar.sub; rw [ite_eq_right (by decide)]
    congr 1; apply UScalar.eq_of_val_eq
    change (BitVec.ofNat UScalarTy.Usize.numBits 20).toNat = 20
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (0#usize).hBounds; scalar_tac)]
  set padWord : Std.U64 := ⟨(31#u64).bv <<< shU.val⟩
  set a := Std.Array.set self.state wU ((self.state.val[wU.val]'(by rw [self.state.property]; simp [hwU_val]; omega)) ^^^ padWord)
  have hidx2 := array_index_ok a 20#usize (by decide)
  have hmut2 := array_index_mut_ok a 20#usize (by decide)
  set a1 := Std.Array.set a 20#usize ((a.val[20]'(by rw [a.property]; decide)) ^^^ ⟨(1#u64).bv <<< 63⟩)
  refine ⟨{ self with state := a1 }, ?_, ?_⟩
  · unfold shake.Shake_1168.pad sponge_cursor.SpongeCursor_1168.pos
    have hfrom : core.convert.num.FromU64U8.from shake.pad.SHAKE_PAD = 31#u64 := by
      unfold shake.pad.SHAKE_PAD; rfl
    apply bind_step (show ok posU = ok posU from rfl)
    apply bind_step hw_ok
    apply bind_step hb_ok
    rw [hfrom]; simp only [lift, bind_ok]
    apply bind_step hsh_eq
    apply bind_step hpad_sh
    apply bind_step hidx1
    apply bind_step hmut1
    apply bind_step h1sh
    apply bind_step h168_div
    apply bind_step h21_sub
    have h20v : (20#usize).val = 20 := rfl
    apply bind_step hidx2
    apply bind_step hmut2
    rfl
  · have ha_eq : stateToVcvio a = vcvioXorByte (stateToVcvio self.state) self.cursor.pos 0x1f := by
      have ha_sponge : a = spongeXorByte self.state self.cursor.pos 31#u8 := by
        apply Std.Array.ext
        apply List.ext_getElem
        · simp [a, Std.Array.set, spongeXorByte, Array.from_val, self.state.property]
        · intro i hi1 hi2
          simp only [a, Std.Array.set, spongeXorByte, Array.from_val, List.getElem_mapIdx, hwU_val]
          by_cases heq : i = self.cursor.pos / 8
          · subst heq
            rw [List.getElem_set_self, ite_eq_left rfl]
            apply UScalar.eq_of_val_eq
            have hlt25 : self.cursor.pos / 8 < self.state.val.length := by rw [self.state.property]; simp; omega
            change ((self.state.val[self.cursor.pos / 8]'hlt25).bv ^^^ padWord.bv).toNat =
              ((self.state.val[self.cursor.pos / 8]'hlt25).bv ^^^
                BitVec.ofNat 64 ((31#u8).val <<< (self.cursor.pos % 8 * 8))).toNat
            congr 2
            apply BitVec.eq_of_toNat_eq
            change ((31#u64).bv <<< shU.val).toNat = ((31#u8).val <<< (self.cursor.pos % 8 * 8)) % 2 ^ 64
            rw [BitVec.toNat_shiftLeft, hsh_val']
            have hcomm : 8 * (self.cursor.pos % 8) = (self.cursor.pos % 8) * 8 := Nat.mul_comm _ _
            rw [hcomm]; rfl
          · rw [List.getElem_set_ne (Ne.symm heq), ite_eq_right heq]
      rw [ha_sponge, stateToVcvio_spongeXorByte self.state self.cursor.pos (by omega) 31#u8]; rfl
    have ha1_sponge : a1 = spongeXorByte a 167 128#u8 := by
      apply Std.Array.ext
      apply List.ext_getElem
      · simp [a1, Std.Array.set, spongeXorByte, Array.from_val, a.property]
      · intro i hi1 hi2
        have h20v : (20#usize).val = 20 := rfl
        simp only [a1, Std.Array.set, spongeXorByte, Array.from_val, List.getElem_mapIdx, h20v]
        by_cases heq : i = 20
        · subst heq
          rw [List.getElem_set_self, ite_eq_left rfl]
          have hbit : ((1#u64).bv <<< 63 : BitVec 64) = BitVec.ofNat 64 ((128#u8).val <<< 56) := by decide
          exact congrArg (fun x : BitVec 64 => (⟨(a.val[20]'(by rw [a.property]; decide)).bv ^^^ x⟩ : Std.U64)) hbit
        · rw [List.getElem_set_ne (Ne.symm heq), ite_eq_right heq]
    rw [ha1_sponge, stateToVcvio_spongeXorByte a 167 (by decide) 128#u8, ha_eq]; rfl

/-! ## Part 9: Streaming XOF Squeeze Equivalence (`squeezeXof` byte-by-byte) -/

/-- Byte `idx` of the infinite XOF stream from initial post-absorb state `init` at rate `rate`. -/
def xofByte (init : _root_.Array UInt64) (rate idx : ℕ) : UInt8 :=
  vcvioGetByte (VCVio.Algorithms.Keccak.squeezeFullBlocks init rate (idx / rate)).1 (idx % rate)

theorem squeezeXof_getElem (init : _root_.Array UInt64) (rate outLen idx : ℕ)
    (hrate : 0 < rate) (hidx : idx < outLen) :
    (VCVio.Algorithms.Keccak.squeezeXof init rate outLen)[idx]'(by simp [hrate, hidx]) =
      xofByte init rate idx := by
  have hfull_get : ∀ (blocks i : ℕ) (hi : i < blocks * rate),
      (VCVio.Algorithms.Keccak.squeezeFullBlocks init rate blocks).2[i]'(by simp [hi]) =
        xofByte init rate i := by
    intro blocks
    induction blocks with
    | zero => intro i hi; omega
    | succ b ih =>
      intro i hi
      simp only [VCVio.Algorithms.Keccak.squeezeFullBlocks]
      by_cases hlt : i < b * rate
      · rw [ByteArray.getElem_append_left (by simp [hlt])]
        exact ih i hlt
      · rw [ByteArray.getElem_append_right (by simp; omega)]
        have hdiv_eq : i / rate = b := by
          have h1 : b * rate ≤ i := by omega
          have h2 : i < (b + 1) * rate := by linarith [Nat.succ_mul b rate]
          exact Nat.div_eq_of_lt_le h1 (by omega)
        have hsub : i - (VCVio.Algorithms.Keccak.squeezeFullBlocks init rate b).2.size = i % rate := by
          simp only [VCVio.Algorithms.Keccak.squeezeFullBlocks_size]
          have := Nat.div_add_mod i rate
          rw [hdiv_eq, Nat.mul_comm] at this; omega
        simp only [VCVio.Algorithms.Keccak.squeeze, hsub, xofByte, hdiv_eq, vcvioGetByte]
        change (_root_.Array.ofFn _)[i % rate]'(by simp [Nat.mod_lt i hrate]) = _
        rw [_root_.Array.getElem_ofFn]
  simp only [VCVio.Algorithms.Keccak.squeezeXof, ite_eq_right (Nat.ne_of_gt hrate)]
  by_cases hlt : idx < (outLen / rate) * rate
  · rw [ByteArray.getElem_append_left (by simp [hlt])]
    exact hfull_get (outLen / rate) idx hlt
  · rw [ByteArray.getElem_append_right (by simp; omega)]
    have hdiv_eq : idx / rate = outLen / rate := by
      have h1 : (outLen / rate) * rate ≤ idx := by omega
      have h2 : idx < (outLen / rate + 1) * rate := by
        have := Nat.div_add_mod outLen rate
        have := Nat.mod_lt outLen hrate
        nlinarith
      exact Nat.div_eq_of_lt_le h1 (by omega)
    have hsub : idx - (VCVio.Algorithms.Keccak.squeezeFullBlocks init rate (outLen / rate)).2.size = idx % rate := by
      simp only [VCVio.Algorithms.Keccak.squeezeFullBlocks_size]
      have := Nat.div_add_mod idx rate
      rw [hdiv_eq, Nat.mul_comm] at this; omega
    simp only [VCVio.Algorithms.Keccak.squeeze, hsub, xofByte, hdiv_eq, vcvioGetByte]
    have hmod_lt : idx % rate < outLen % rate := by
      have h1 := Nat.div_add_mod idx rate
      have h2 := Nat.div_add_mod outLen rate
      rw [hdiv_eq] at h1; omega
    change (_root_.Array.ofFn _)[idx % rate]'(by simp [hmod_lt]) = _
    rw [_root_.Array.getElem_ofFn]

/-- Reader invariant at byte offset `offset` of XOF stream `init` (rate `rate`). -/
def ReaderInv (init : _root_.Array UInt64) (rate offset : ℕ)
    (pos : ℕ) (st : Array Std.U64 25#usize) : Prop :=
  pos = offset % rate ∧
  if offset % rate = 0 then
    VCVio.Algorithms.Keccak.f1600 (stateToVcvio st) =
      (VCVio.Algorithms.Keccak.squeezeFullBlocks init rate (offset / rate)).1
  else
    stateToVcvio st =
      (VCVio.Algorithms.Keccak.squeezeFullBlocks init rate (offset / rate)).1

private theorem spongeSqueezeVec_refines (init : _root_.Array UInt64)
    (n offset : ℕ) (pos : ℕ) (st : Array Std.U64 25#usize)
    (hinv : ReaderInv init 136 offset pos st) :
    ∃ (cur' : sponge_cursor.SpongeCursor) (st' : Array Std.U64 25#usize)
      (bytes : { l : List Std.U8 // l.length = n }),
      spongeSqueezeVec keccak.backends.soft.keccak_p n pos st = ok (cur', st', bytes) ∧
      ReaderInv init 136 (offset + n) cur'.pos st' ∧
      ∀ i (hi : i < n), u8ToVcvio (bytes.val[i]'(by rw [bytes.property]; exact hi)) =
        xofByte init 136 (offset + i) := by
  induction n generalizing offset pos st with
  | zero =>
    exact ⟨{ pos := pos }, st, ⟨[], rfl⟩, rfl, by simpa using hinv, fun i hi => by omega⟩
  | succ m ih =>
    obtain ⟨hpos_eq, hst_eq⟩ := hinv
    have hpos_lt : pos < 136 := by rw [hpos_eq]; exact Nat.mod_lt _ (by decide)
    -- Step 1: obtain st1 such that stateToVcvio st1 = (squeezeFullBlocks init 136 (offset / 136)).1
    have hstep1 : ∃ st1 : Array Std.U64 25#usize,
        (if pos = 0 then keccak.backends.soft.keccak_p st else ok st) = ok st1 ∧
        stateToVcvio st1 = (VCVio.Algorithms.Keccak.squeezeFullBlocks init 136 (offset / 136)).1 := by
      by_cases hp0 : pos = 0
      · rw [ite_eq_left hp0]
        obtain ⟨st1, hperm, hperm_vcvio⟩ := keccak_p_refines_vcvio st
        have hmod0 : offset % 136 = 0 := by omega
        rw [ite_eq_left hmod0] at hst_eq
        exact ⟨st1, hperm, hperm_vcvio.trans hst_eq⟩
      · rw [ite_eq_right hp0]
        have hmod_ne : offset % 136 ≠ 0 := by omega
        rw [ite_eq_right hmod_ne] at hst_eq
        exact ⟨st, rfl, hst_eq⟩
    obtain ⟨st1, hst1_ok, hst1_vcvio⟩ := hstep1
    set b := spongeGetByte st1 pos
    set nextPos := if pos + 1 = 136 then 0 else pos + 1
    have hinv_next : ReaderInv init 136 (offset + 1) nextPos st1 := by
      constructor
      · simp only [nextPos]
        by_cases hwrap : pos + 1 = 136
        · rw [ite_eq_left hwrap]
          have : (offset + 1) % 136 = 0 := by omega
          exact this.symm
        · rw [ite_eq_right hwrap]
          have : (offset + 1) % 136 = pos + 1 := by omega
          exact this.symm
      · by_cases hwrap : pos + 1 = 136
        · have hmod0 : (offset + 1) % 136 = 0 := by omega
          have hdiv1 : (offset + 1) / 136 = offset / 136 + 1 := by omega
          rw [ite_eq_left hmod0, hdiv1, VCVio.Algorithms.Keccak.squeezeFullBlocks, hst1_vcvio]
        · have hmod_ne : (offset + 1) % 136 ≠ 0 := by omega
          have hdiv0 : (offset + 1) / 136 = offset / 136 := by omega
          rw [ite_eq_right hmod_ne, hdiv0, hst1_vcvio]
    obtain ⟨cur', st', restSub, hrec, hinv', hbytes⟩ := ih (offset + 1) nextPos st1 hinv_next
    refine ⟨cur', st', ⟨b :: restSub.val, by simp [restSub.property]⟩, ?_, ?_, ?_⟩
    · unfold spongeSqueezeVec
      apply bind_step hst1_ok
      apply bind_step hrec
      rfl
    · simpa [Nat.add_assoc, Nat.add_comm 1 m] using hinv'
    · intro i hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.add_zero, b, xofByte]
        rw [u8ToVcvio_spongeGetByte st1 pos (by omega), hst1_vcvio, hpos_eq]
      | succ j =>
        simp only [List.getElem_cons_succ]
        have := hbytes j (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

private theorem spongeSqueezeVec168_refines (init : _root_.Array UInt64)
    (n offset : ℕ) (pos : ℕ) (st : Array Std.U64 25#usize)
    (hinv : ReaderInv init 168 offset pos st) :
    ∃ (cur' : sponge_cursor.SpongeCursor_1) (st' : Array Std.U64 25#usize)
      (bytes : { l : List Std.U8 // l.length = n }),
      spongeSqueezeVec168 keccak.backends.soft.keccak_p n pos st = ok (cur', st', bytes) ∧
      ReaderInv init 168 (offset + n) cur'.pos st' ∧
      ∀ i (hi : i < n), u8ToVcvio (bytes.val[i]'(by rw [bytes.property]; exact hi)) =
        xofByte init 168 (offset + i) := by
  induction n generalizing offset pos st with
  | zero =>
    exact ⟨{ pos := pos }, st, ⟨[], rfl⟩, rfl, by simpa using hinv, fun i hi => by omega⟩
  | succ m ih =>
    obtain ⟨hpos_eq, hst_eq⟩ := hinv
    have hpos_lt : pos < 168 := by rw [hpos_eq]; exact Nat.mod_lt _ (by decide)
    have hstep1 : ∃ st1 : Array Std.U64 25#usize,
        (if pos = 0 then keccak.backends.soft.keccak_p st else ok st) = ok st1 ∧
        stateToVcvio st1 = (VCVio.Algorithms.Keccak.squeezeFullBlocks init 168 (offset / 168)).1 := by
      by_cases hp0 : pos = 0
      · rw [ite_eq_left hp0]
        obtain ⟨st1, hperm, hperm_vcvio⟩ := keccak_p_refines_vcvio st
        have hmod0 : offset % 168 = 0 := by omega
        rw [ite_eq_left hmod0] at hst_eq
        exact ⟨st1, hperm, hperm_vcvio.trans hst_eq⟩
      · rw [ite_eq_right hp0]
        have hmod_ne : offset % 168 ≠ 0 := by omega
        rw [ite_eq_right hmod_ne] at hst_eq
        exact ⟨st, rfl, hst_eq⟩
    obtain ⟨st1, hst1_ok, hst1_vcvio⟩ := hstep1
    set b := spongeGetByte st1 pos
    set nextPos := if pos + 1 = 168 then 0 else pos + 1
    have hinv_next : ReaderInv init 168 (offset + 1) nextPos st1 := by
      constructor
      · simp only [nextPos]
        by_cases hwrap : pos + 1 = 168
        · rw [ite_eq_left hwrap]; exact (show (offset + 1) % 168 = 0 by omega).symm
        · rw [ite_eq_right hwrap]; exact (show (offset + 1) % 168 = pos + 1 by omega).symm
      · by_cases hwrap : pos + 1 = 168
        · have hmod0 : (offset + 1) % 168 = 0 := by omega
          have hdiv1 : (offset + 1) / 168 = offset / 168 + 1 := by omega
          rw [ite_eq_left hmod0, hdiv1, VCVio.Algorithms.Keccak.squeezeFullBlocks, hst1_vcvio]
        · have hmod_ne : (offset + 1) % 168 ≠ 0 := by omega
          have hdiv0 : (offset + 1) / 168 = offset / 168 := by omega
          rw [ite_eq_right hmod_ne, hdiv0, hst1_vcvio]
    obtain ⟨cur', st', restSub, hrec, hinv', hbytes⟩ := ih (offset + 1) nextPos st1 hinv_next
    refine ⟨cur', st', ⟨b :: restSub.val, by simp [restSub.property]⟩, ?_, ?_, ?_⟩
    · unfold spongeSqueezeVec168
      apply bind_step hst1_ok
      apply bind_step hrec
      rfl
    · simpa [Nat.add_assoc, Nat.add_comm 1 m] using hinv'
    · intro i hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.add_zero, b, xofByte]
        rw [u8ToVcvio_spongeGetByte st1 pos (by omega), hst1_vcvio, hpos_eq]
      | succ j =>
        simp only [List.getElem_cons_succ]
        have := hbytes j (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

/-! ## Part 10: High-level `ShakeState` (SHAKE256 & SHAKE128) and `MuBuilder.internal` Refinement -/

/-- State invariant for an absorbing `ShakeState` (SHAKE256, rate 136) holding absorbed `input`. -/
def Shake256AbsorbingInv (input : ByteArray) (s : ml_dsa.crypto.ShakeState) : Prop :=
  ∃ sp : shake.Shake, s = ml_dsa.crypto.ShakeState.Absorbing sp ∧
    (sp.cursor.pos, stateToVcvio sp.state) =
      vcvioStreamAbsorb 136 0 (_root_.Array.replicate 25 0) input.data.toList

/-- State invariant for a squeezing `ShakeState` (SHAKE256, rate 136) at byte `offset` of `input`. -/
def Shake256SqueezingInv (input : ByteArray) (offset : ℕ) (s : ml_dsa.crypto.ShakeState) : Prop :=
  ∃ rd : shake.ShakeReader, s = ml_dsa.crypto.ShakeState.Squeezing rd ∧
    ReaderInv (VCVio.Algorithms.Keccak.absorb input 136 0x1f) 136 offset rd.cursor.pos rd.state

/-- State invariant for an absorbing `ShakeState_1` (SHAKE128, rate 168) holding absorbed `input`. -/
def Shake128AbsorbingInv (input : ByteArray) (s : ml_dsa.crypto.ShakeState_1) : Prop :=
  ∃ sp : shake.Shake_1, s = ml_dsa.crypto.ShakeState_1.Absorbing sp ∧
    (sp.cursor.pos, stateToVcvio sp.state) =
      vcvioStreamAbsorb 168 0 (_root_.Array.replicate 25 0) input.data.toList

/-- State invariant for a squeezing `ShakeState_1` (SHAKE128, rate 168) at byte `offset` of `input`. -/
def Shake128SqueezingInv (input : ByteArray) (offset : ℕ) (s : ml_dsa.crypto.ShakeState_1) : Prop :=
  ∃ rd : shake.ShakeReader_1, s = ml_dsa.crypto.ShakeState_1.Squeezing rd ∧
    ReaderInv (VCVio.Algorithms.Keccak.absorb input 168 0x1f) 168 offset rd.cursor.pos rd.state

private theorem cloneListLen_id {α : Type} (l : List α) :
    Aeneas.Std.Mono.cloneListLen (fun x => ok x) l = ok ⟨l, rfl⟩ := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold Aeneas.Std.Mono.cloneListLen
    simp only [bind_ok, ih]

private theorem ha_clone_u64_25 (a : Array Std.U64 25#usize) :
    Aeneas.Std.Mono.ha_clone a = ok a := by
  unfold Aeneas.Std.Mono.ha_clone Aeneas.Std.Mono.MonoClone.clone
    Aeneas.Std.Mono.instMonoCloneArray
  have hcl : Aeneas.Std.Mono.cloneListLen Aeneas.Std.Mono.MonoClone.clone a.val = ok ⟨a.val, rfl⟩ :=
    cloneListLen_id a.val
  dsimp only
  rw [hcl, bind_ok]
  congr 1; apply Std.Array.ext; simp

private theorem ha_default_u64_25 :
    (Aeneas.Std.Mono.ha_default : Result (Array Std.U64 25#usize)) = ok (Array.repeat 25#usize 0#u64) := by
  unfold Aeneas.Std.Mono.ha_default Aeneas.Std.Mono.MonoDefault.default
    Aeneas.Std.Mono.instMonoDefaultArray
  simp [Aeneas.Std.Mono.MonoDefault.default]

private theorem ha_default_u8_64 :
    (Aeneas.Std.Mono.ha_default : Result (Array Std.U8 64#usize)) = ok (Array.repeat 64#usize 0#u8) := by
  unfold Aeneas.Std.Mono.ha_default Aeneas.Std.Mono.MonoDefault.default
    Aeneas.Std.Mono.instMonoDefaultArray
  simp [Aeneas.Std.Mono.MonoDefault.default]

private theorem ha_default_u8_48 :
    (Aeneas.Std.Mono.ha_default : Result (Array Std.U8 48#usize)) = ok (Array.repeat 48#usize 0#u8) := by
  unfold Aeneas.Std.Mono.ha_default Aeneas.Std.Mono.MonoDefault.default
    Aeneas.Std.Mono.instMonoDefaultArray
  simp [Aeneas.Std.Mono.MonoDefault.default]

private theorem with_f1600_eq (k : keccak.Keccak) (st : Array Std.U64 25#usize)
    (sc : sponge_cursor.SpongeCursor) (data : Slice Std.U8)
    (sc1 : sponge_cursor.SpongeCursor) (st1 : Array Std.U64 25#usize)
    (h : spongeAbsorbAux keccak.backends.soft.keccak_p sc.pos st data.val = ok (sc1, st1)) :
    keccak.Keccak.with_f1600 k (st, sc, data) = ok ((st1, sc, data), (st, sc1, data)) := by
  have h1 : keccak.Keccak.with_p1600.Closure.Insts.KeccakBackendsBackendClosure.call_once (st, sc, data) =
      ok ((st1, sc, data), (st, sc1, data)) := by
    unfold keccak.Keccak.with_p1600.Closure.Insts.KeccakBackendsBackendClosure.call_once
      keccak.backends.soft.Backend.Insts.KeccakBackendsBackend.get_p1600
      shake.UpdateShake136.update.closure.Insts.CoreOpsFunctionFnOnceTupleArrowMut0ArrayU6425.call_once
      sponge_cursor.SpongeCursor136.absorb_u64_le
    apply bind_step (rfl : ok keccak.backends.soft.keccak_p = ok _)
    apply bind_step (by apply bind_step h; rfl)
    rfl
  have h2 : keccak.Keccak.with_backend k (st, sc, data) = ok ((st1, sc, data), (st, sc1, data)) := by
    unfold keccak.Keccak.with_backend; apply bind_step h1; rfl
  have h3 : keccak.Keccak.with_p1600 k (st, sc, data) = ok ((st1, sc, data), (st, sc1, data)) := by
    unfold keccak.Keccak.with_p1600; apply bind_step h2; rfl
  unfold keccak.Keccak.with_f1600; apply bind_step h3; rfl

private theorem with_f1600_2_eq (k : keccak.Keccak) (st : Array Std.U64 25#usize)
    (sc : sponge_cursor.SpongeCursor_1) (data : Slice Std.U8)
    (sc1 : sponge_cursor.SpongeCursor_1) (st1 : Array Std.U64 25#usize)
    (h : spongeAbsorbAux168 keccak.backends.soft.keccak_p sc.pos st data.val = ok (sc1, st1)) :
    keccak.Keccak.with_f1600_2 k (st, sc, data) = ok ((st1, sc, data), (st, sc1, data)) := by
  have h1 : keccak.Keccak.with_p1600.Closure_2.Insts.KeccakBackendsBackendClosure.call_once (st, sc, data) =
      ok ((st1, sc, data), (st, sc1, data)) := by
    unfold keccak.Keccak.with_p1600.Closure_2.Insts.KeccakBackendsBackendClosure.call_once
      keccak.backends.soft.Backend.Insts.KeccakBackendsBackend.get_p1600
      shake.UpdateShake_1168.update.closure.Insts.CoreOpsFunctionFnOnceTupleArrowMut0ArrayU6425.call_once
      sponge_cursor.SpongeCursor_1168.absorb_u64_le
    apply bind_step (rfl : ok keccak.backends.soft.keccak_p = ok _)
    apply bind_step (by apply bind_step h; rfl)
    rfl
  have h2 : keccak.Keccak.with_backend_2 k (st, sc, data) = ok ((st1, sc, data), (st, sc1, data)) := by
    unfold keccak.Keccak.with_backend_2; apply bind_step h1; rfl
  have h3 : keccak.Keccak.with_p1600_2 k (st, sc, data) = ok ((st1, sc, data), (st, sc1, data)) := by
    unfold keccak.Keccak.with_p1600_2; apply bind_step h2; rfl
  unfold keccak.Keccak.with_f1600_2; apply bind_step h3; rfl

private theorem with_f1600_1_eq (k : keccak.Keccak) (st : Array Std.U64 25#usize)
    (sc : sponge_cursor.SpongeCursor) (buf : Slice Std.U8)
    (sc1 : sponge_cursor.SpongeCursor) (st1 : Array Std.U64 25#usize)
    (bytesSub : { l : List Std.U8 // l.length = buf.val.length })
    (h : spongeSqueezeVec keccak.backends.soft.keccak_p buf.val.length sc.pos st = ok (sc1, st1, bytesSub)) :
    let out := Slice.from bytesSub.val (by rw [bytesSub.property]; exact buf.property)
    keccak.Keccak.with_f1600_1 k (st, sc, buf) =
      ok ((st1, sc, buf), (st, sc1, buf), (st, sc, out)) := by
  intro out
  have h0 : sponge_cursor.SpongeCursor136.squeeze_read_u64_le sc st keccak.backends.soft.keccak_p buf =
      ok (sc1, st1, out) := by
    unfold sponge_cursor.SpongeCursor136.squeeze_read_u64_le
    apply bind_step h; rfl
  have h1 : keccak.Keccak.with_p1600.Closure_1.Insts.KeccakBackendsBackendClosure.call_once (st, sc, buf) =
      ok ((st1, sc, buf), (st, sc1, buf), (st, sc, out)) := by
    unfold keccak.Keccak.with_p1600.Closure_1.Insts.KeccakBackendsBackendClosure.call_once
      keccak.backends.soft.Backend.Insts.KeccakBackendsBackend.get_p1600
      shake.XofReaderShakeReader136.read.closure.Insts.CoreOpsFunctionFnOnceTupleArrowMut0ArrayU6425.call_once
    apply bind_step (rfl : ok keccak.backends.soft.keccak_p = ok _)
    apply bind_step (by apply bind_step h0; rfl)
    rfl
  have h2 : keccak.Keccak.with_backend_1 k (st, sc, buf) =
      ok ((st1, sc, buf), (st, sc1, buf), (st, sc, out)) := by
    unfold keccak.Keccak.with_backend_1; apply bind_step h1; rfl
  have h3 : keccak.Keccak.with_p1600_1 k (st, sc, buf) =
      ok ((st1, sc, buf), (st, sc1, buf), (st, sc, out)) := by
    unfold keccak.Keccak.with_p1600_1; apply bind_step h2; rfl
  unfold keccak.Keccak.with_f1600_1; apply bind_step h3; rfl

private theorem with_f1600_3_eq (k : keccak.Keccak) (st : Array Std.U64 25#usize)
    (sc : sponge_cursor.SpongeCursor_1) (buf : Slice Std.U8)
    (sc1 : sponge_cursor.SpongeCursor_1) (st1 : Array Std.U64 25#usize)
    (bytesSub : { l : List Std.U8 // l.length = buf.val.length })
    (h : spongeSqueezeVec168 keccak.backends.soft.keccak_p buf.val.length sc.pos st = ok (sc1, st1, bytesSub)) :
    let out := Slice.from bytesSub.val (by rw [bytesSub.property]; exact buf.property)
    keccak.Keccak.with_f1600_3 k (st, sc, buf) =
      ok ((st1, sc, buf), (st, sc1, buf), (st, sc, out)) := by
  intro out
  have h0 : sponge_cursor.SpongeCursor_1168.squeeze_read_u64_le sc st keccak.backends.soft.keccak_p buf =
      ok (sc1, st1, out) := by
    unfold sponge_cursor.SpongeCursor_1168.squeeze_read_u64_le
    apply bind_step h; rfl
  have h1 : keccak.Keccak.with_p1600.Closure_3.Insts.KeccakBackendsBackendClosure.call_once (st, sc, buf) =
      ok ((st1, sc, buf), (st, sc1, buf), (st, sc, out)) := by
    unfold keccak.Keccak.with_p1600.Closure_3.Insts.KeccakBackendsBackendClosure.call_once
      keccak.backends.soft.Backend.Insts.KeccakBackendsBackend.get_p1600
      shake.XofReaderShakeReader_1168.read.closure.Insts.CoreOpsFunctionFnOnceTupleArrowMut0ArrayU6425.call_once
    apply bind_step (rfl : ok keccak.backends.soft.keccak_p = ok _)
    apply bind_step (by apply bind_step h0; rfl)
    rfl
  have h2 : keccak.Keccak.with_backend_3 k (st, sc, buf) =
      ok ((st1, sc, buf), (st, sc1, buf), (st, sc, out)) := by
    unfold keccak.Keccak.with_backend_3; apply bind_step h1; rfl
  have h3 : keccak.Keccak.with_p1600_3 k (st, sc, buf) =
      ok ((st1, sc, buf), (st, sc1, buf), (st, sc, out)) := by
    unfold keccak.Keccak.with_p1600_3; apply bind_step h2; rfl
  unfold keccak.Keccak.with_f1600_3; apply bind_step h3; rfl

theorem shake256_default_spec :
    ∃ s, ml_dsa.crypto.ShakeState.Insts.CoreDefaultDefault.default = ok s ∧
      Shake256AbsorbingInv ByteArray.empty s := by
  refine ⟨ml_dsa.crypto.ShakeState.Absorbing
    { state := Array.repeat 25#usize 0#u64, cursor := { pos := 0 }, keccak := () }, ?_, ?_⟩
  · unfold ml_dsa.crypto.ShakeState.Insts.CoreDefaultDefault.default
      shake.Shake.Insts.CoreDefaultDefault.default
      sponge_cursor.SpongeCursor.Insts.CoreDefaultDefault.default
      keccak.Keccak.new keccak.Keccak.Insts.CoreDefaultDefault.default
    rw [ha_default_u64_25]; simp only [bind_ok]
  · refine ⟨_, rfl, ?_⟩
    have hemp : ByteArray.empty.data.toList = [] := rfl
    rw [hemp, vcvioStreamAbsorb]
    apply Prod.ext rfl
    apply _root_.Array.ext
    · simp [stateToVcvio_size]
    · intro i hi1 hi2
      simp [stateToVcvio, Array.repeat, Array.from_val, u64ToVcvio]

theorem shake128_default_spec :
    ∃ s, ml_dsa.crypto.ShakeState_1.Insts.CoreDefaultDefault.default = ok s ∧
      Shake128AbsorbingInv ByteArray.empty s := by
  refine ⟨ml_dsa.crypto.ShakeState_1.Absorbing
    { state := Array.repeat 25#usize 0#u64, cursor := { pos := 0 }, keccak := () }, ?_, ?_⟩
  · unfold ml_dsa.crypto.ShakeState_1.Insts.CoreDefaultDefault.default
      shake.Shake_1.Insts.CoreDefaultDefault.default
      sponge_cursor.SpongeCursor_1.Insts.CoreDefaultDefault.default
      keccak.Keccak.new keccak.Keccak.Insts.CoreDefaultDefault.default
    rw [ha_default_u64_25]; simp only [bind_ok]
  · refine ⟨_, rfl, ?_⟩
    have hemp : ByteArray.empty.data.toList = [] := rfl
    rw [hemp, vcvioStreamAbsorb]
    apply Prod.ext rfl
    apply _root_.Array.ext
    · simp [stateToVcvio_size]
    · intro i hi1 hi2
      simp [stateToVcvio, Array.repeat, Array.from_val, u64ToVcvio]

theorem shake256_absorb_spec {acc : ByteArray} {s : ml_dsa.crypto.ShakeState}
    (hinv : Shake256AbsorbingInv acc s) (data : Slice Std.U8) :
    ∃ s', ml_dsa.crypto.ShakeStateShake136.absorb s data = ok s' ∧
      Shake256AbsorbingInv (acc ++ listU8ToByteArray data.val) s' := by
  obtain ⟨sp, rfl, hsp⟩ := hinv
  have hpos_lt : sp.cursor.pos < 136 := by
    have h1 : sp.cursor.pos = (vcvioStreamAbsorb 136 0 (_root_.Array.replicate 25 0) acc.data.toList).1 :=
      congrArg Prod.fst hsp
    rw [vcvioStreamAbsorb_pos 136 (by decide) 0 (by decide)] at h1
    rw [h1]; exact Nat.mod_lt _ (by decide)
  obtain ⟨cur', st', habs, habs_vcvio⟩ := spongeAbsorbAux_refines sp.cursor.pos hpos_lt sp.state data.val
  refine ⟨ml_dsa.crypto.ShakeState.Absorbing { sp with state := st', cursor := cur' }, ?_, ?_⟩
  · unfold ml_dsa.crypto.ShakeStateShake136.absorb shake.Shake.Insts.DigestUpdate.update
    apply bind_step (by apply bind_step (with_f1600_eq sp.keccak sp.state sp.cursor data cur' st' habs); rfl)
    rfl
  · refine ⟨_, rfl, ?_⟩
    have happ : (acc ++ listU8ToByteArray data.val).data.toList =
        acc.data.toList ++ data.val.map u8ToVcvio := by
      simp [listU8ToByteArray]
    rw [happ, vcvioStreamAbsorb_append, ← hsp]
    exact habs_vcvio

theorem shake128_absorb_spec {acc : ByteArray} {s : ml_dsa.crypto.ShakeState_1}
    (hinv : Shake128AbsorbingInv acc s) (data : Slice Std.U8) :
    ∃ s', ml_dsa.crypto.ShakeState_1Shake_1168.absorb s data = ok s' ∧
      Shake128AbsorbingInv (acc ++ listU8ToByteArray data.val) s' := by
  obtain ⟨sp, rfl, hsp⟩ := hinv
  have hpos_lt : sp.cursor.pos < 168 := by
    have h1 : sp.cursor.pos = (vcvioStreamAbsorb 168 0 (_root_.Array.replicate 25 0) acc.data.toList).1 :=
      congrArg Prod.fst hsp
    rw [vcvioStreamAbsorb_pos 168 (by decide) 0 (by decide)] at h1
    rw [h1]; exact Nat.mod_lt _ (by decide)
  obtain ⟨cur', st', habs, habs_vcvio⟩ := spongeAbsorbAux168_refines sp.cursor.pos hpos_lt sp.state data.val
  refine ⟨ml_dsa.crypto.ShakeState_1.Absorbing { sp with state := st', cursor := cur' }, ?_, ?_⟩
  · unfold ml_dsa.crypto.ShakeState_1Shake_1168.absorb shake.Shake_1.Insts.DigestUpdate.update
    apply bind_step (by apply bind_step (with_f1600_2_eq sp.keccak sp.state sp.cursor data cur' st' habs); rfl)
    rfl
  · refine ⟨_, rfl, ?_⟩
    have happ : (acc ++ listU8ToByteArray data.val).data.toList =
        acc.data.toList ++ data.val.map u8ToVcvio := by
      simp [listU8ToByteArray]
    rw [happ, vcvioStreamAbsorb_append, ← hsp]
    exact habs_vcvio

theorem shake256_squeeze_from_absorbing_spec {input : ByteArray} {s : ml_dsa.crypto.ShakeState}
    (hinv : Shake256AbsorbingInv input s) (buf : Slice Std.U8) :
    ∃ (s' : ml_dsa.crypto.ShakeState) (out : Slice Std.U8),
      ml_dsa.crypto.ShakeStateShake136.squeeze s buf = ok (s', fun x => x, out) ∧
      Shake256SqueezingInv input buf.val.length s' ∧
      listU8ToByteArray out.val = VCVio.Algorithms.Keccak.shake256 input buf.val.length := by
  obtain ⟨sp, rfl, hsp⟩ := hinv
  have hpos_eq : sp.cursor.pos = input.size % 136 := by
    have h1 : sp.cursor.pos = (vcvioStreamAbsorb 136 0 (_root_.Array.replicate 25 0) input.data.toList).1 :=
      congrArg Prod.fst hsp
    rw [vcvioStreamAbsorb_pos 136 (by decide) 0 (by decide), Nat.zero_add, Array.length_toList] at h1
    exact h1
  have hpos_lt : sp.cursor.pos < 136 := by rw [hpos_eq]; exact Nat.mod_lt _ (by decide)
  obtain ⟨sp1, hpad, hpad_vcvio⟩ := shake136_pad_refines sp hpos_lt
  have hinit : VCVio.Algorithms.Keccak.f1600 (stateToVcvio sp1.state) =
      VCVio.Algorithms.Keccak.absorb input 136 0x1f := by
    rw [hpad_vcvio]
    have hs_sz : (stateToVcvio sp.state).size = 25 := stateToVcvio_size _
    have h1 := vcvioPad_eq_streamAbsorb 136 (by decide) (by decide) sp.cursor.pos hpos_lt
      (stateToVcvio sp.state) hs_sz 0x1f (by decide)
    rw [h1, hpos_eq]
    have h2 := vcvioStreamAbsorb_eq_vcvio_absorb input 136 (by decide) 0x1f
    rw [← h2, vcvioStreamAbsorb_append, ← hsp, hpos_eq]
  have hr0 : ReaderInv (VCVio.Algorithms.Keccak.absorb input 136 0x1f) 136 0 0 sp1.state := by
    refine ⟨rfl, ?_⟩; simpa [VCVio.Algorithms.Keccak.squeezeFullBlocks] using hinit
  obtain ⟨cur', st', bytesSub, hsq, hr', hbytes⟩ :=
    spongeSqueezeVec_refines (VCVio.Algorithms.Keccak.absorb input 136 0x1f) buf.val.length 0 0 sp1.state hr0
  set out := Slice.from bytesSub.val (by rw [bytesSub.property]; exact buf.property)
  refine ⟨ml_dsa.crypto.ShakeState.Squeezing { state := st', cursor := cur', keccak := sp1.keccak }, out, ?_, ?_, ?_⟩
  · unfold ml_dsa.crypto.ShakeStateShake136.squeeze shake.Shake.Insts.CoreCloneClone.clone
      shake.Shake.Insts.DigestExtendableOutput.finalize_xof shake.ShakeReader.Insts.DigestXofReader.read
      sponge_cursor.SpongeCursor.Insts.CoreCloneClone.clone
      sponge_cursor.SpongeCursor.Insts.CoreDefaultDefault.default
      keccak.Keccak.Insts.CoreCloneClone.clone
    apply bind_step (by apply bind_step (ha_clone_u64_25 sp.state); apply bind_step rfl; apply bind_step rfl; rfl)
    apply bind_step (by apply bind_step hpad; apply bind_step rfl; rfl)
    apply bind_step (by apply bind_step (with_f1600_1_eq sp1.keccak sp1.state { pos := 0 } buf cur' st' bytesSub hsq); rfl)
    rfl
  · exact ⟨_, rfl, by simpa using hr'⟩
  · apply ByteArray.ext
    apply _root_.Array.ext
    · simp [listU8ToByteArray, out, Slice.from_val, bytesSub.property, VCVio.Algorithms.Keccak.shake256]
    · intro i hi1 hi2
      have hilt : i < buf.val.length := by
        simp [listU8ToByteArray, out, Slice.from_val, bytesSub.property] at hi1; exact hi1
      change (listU8ToByteArray out.val)[i]'(by simp [out, Slice.from_val, bytesSub.property, hilt]) =
        (VCVio.Algorithms.Keccak.shake256 input buf.val.length)[i]'(by simp [hilt])
      unfold VCVio.Algorithms.Keccak.shake256
      rw [squeezeXof_getElem _ 136 buf.val.length i (by decide) hilt]
      simp only [listU8ToByteArray, out, Slice.from_val]
      change (bytesSub.val.map u8ToVcvio).toArray[i]'(by simp [bytesSub.property, hilt]) = _
      simp only [List.getElem_toArray, List.getElem_map]
      simpa using hbytes i hilt

theorem shake256_squeeze_from_squeezing_spec {input : ByteArray} {offset : ℕ}
    {s : ml_dsa.crypto.ShakeState} (hinv : Shake256SqueezingInv input offset s) (buf : Slice Std.U8) :
    ∃ (s' : ml_dsa.crypto.ShakeState) (out : Slice Std.U8),
      ml_dsa.crypto.ShakeStateShake136.squeeze s buf = ok (s', fun x => x, out) ∧
      Shake256SqueezingInv input (offset + buf.val.length) s' ∧
      ∃ (hlen : out.val.length = buf.val.length),
      ∀ i (hi : i < buf.val.length),
        u8ToVcvio (out.val[i]'(by rw [hlen]; exact hi)) =
          xofByte (VCVio.Algorithms.Keccak.absorb input 136 0x1f) 136 (offset + i) := by
  obtain ⟨rd, rfl, hrd⟩ := hinv
  obtain ⟨cur', st', bytesSub, hsq, hr', hbytes⟩ :=
    spongeSqueezeVec_refines (VCVio.Algorithms.Keccak.absorb input 136 0x1f) buf.val.length offset rd.cursor.pos rd.state hrd
  set out := Slice.from bytesSub.val (by rw [bytesSub.property]; exact buf.property)
  refine ⟨ml_dsa.crypto.ShakeState.Squeezing { rd with state := st', cursor := cur' }, out, ?_, ⟨_, rfl, hr'⟩,
    ⟨by simp [out, Slice.from_val, bytesSub.property], fun i hi => by
      simp only [out, Slice.from_val]; exact hbytes i hi⟩⟩
  unfold ml_dsa.crypto.ShakeStateShake136.squeeze SliceU8.Insts.CoreConvertAsMutSliceU8.as_mut
    shake.ShakeReader.Insts.DigestXofReader.read
  apply bind_step (rfl : ok (buf, fun s' => s') = ok _)
  apply bind_step (by apply bind_step (with_f1600_1_eq rd.keccak rd.state rd.cursor buf cur' st' bytesSub hsq); rfl)
  rfl

theorem shake128_squeeze_from_absorbing_spec {input : ByteArray} {s : ml_dsa.crypto.ShakeState_1}
    (hinv : Shake128AbsorbingInv input s) (buf : Slice Std.U8) :
    ∃ (s' : ml_dsa.crypto.ShakeState_1) (out : Slice Std.U8),
      ml_dsa.crypto.ShakeState_1Shake_1168.squeeze s buf = ok (s', fun x => x, out) ∧
      Shake128SqueezingInv input buf.val.length s' ∧
      listU8ToByteArray out.val = VCVio.Algorithms.Keccak.shake128 input buf.val.length := by
  obtain ⟨sp, rfl, hsp⟩ := hinv
  have hpos_eq : sp.cursor.pos = input.size % 168 := by
    have h1 : sp.cursor.pos = (vcvioStreamAbsorb 168 0 (_root_.Array.replicate 25 0) input.data.toList).1 :=
      congrArg Prod.fst hsp
    rw [vcvioStreamAbsorb_pos 168 (by decide) 0 (by decide), Nat.zero_add, Array.length_toList] at h1
    exact h1
  have hpos_lt : sp.cursor.pos < 168 := by rw [hpos_eq]; exact Nat.mod_lt _ (by decide)
  obtain ⟨sp1, hpad, hpad_vcvio⟩ := shake168_pad_refines sp hpos_lt
  have hinit : VCVio.Algorithms.Keccak.f1600 (stateToVcvio sp1.state) =
      VCVio.Algorithms.Keccak.absorb input 168 0x1f := by
    rw [hpad_vcvio]
    have hs_sz : (stateToVcvio sp.state).size = 25 := stateToVcvio_size _
    have h1 := vcvioPad_eq_streamAbsorb 168 (by decide) (by decide) sp.cursor.pos hpos_lt
      (stateToVcvio sp.state) hs_sz 0x1f (by decide)
    rw [h1, hpos_eq]
    have h2 := vcvioStreamAbsorb_eq_vcvio_absorb input 168 (by decide) 0x1f
    rw [← h2, vcvioStreamAbsorb_append, ← hsp, hpos_eq]
  have hr0 : ReaderInv (VCVio.Algorithms.Keccak.absorb input 168 0x1f) 168 0 0 sp1.state := by
    refine ⟨rfl, ?_⟩; simpa [VCVio.Algorithms.Keccak.squeezeFullBlocks] using hinit
  obtain ⟨cur', st', bytesSub, hsq, hr', hbytes⟩ :=
    spongeSqueezeVec168_refines (VCVio.Algorithms.Keccak.absorb input 168 0x1f) buf.val.length 0 0 sp1.state hr0
  set out := Slice.from bytesSub.val (by rw [bytesSub.property]; exact buf.property)
  refine ⟨ml_dsa.crypto.ShakeState_1.Squeezing { state := st', cursor := cur', keccak := sp1.keccak }, out, ?_, ?_, ?_⟩
  · unfold ml_dsa.crypto.ShakeState_1Shake_1168.squeeze shake.Shake_1.Insts.CoreCloneClone.clone
      shake.Shake_1.Insts.DigestExtendableOutput.finalize_xof shake.ShakeReader_1.Insts.DigestXofReader.read
      sponge_cursor.SpongeCursor_1.Insts.CoreCloneClone.clone
      sponge_cursor.SpongeCursor_1.Insts.CoreDefaultDefault.default
      keccak.Keccak.Insts.CoreCloneClone.clone
    apply bind_step (by apply bind_step (ha_clone_u64_25 sp.state); apply bind_step rfl; apply bind_step rfl; rfl)
    apply bind_step (by apply bind_step hpad; apply bind_step rfl; rfl)
    apply bind_step (by apply bind_step (with_f1600_3_eq sp1.keccak sp1.state { pos := 0 } buf cur' st' bytesSub hsq); rfl)
    rfl
  · exact ⟨_, rfl, by simpa using hr'⟩
  · apply ByteArray.ext
    apply _root_.Array.ext
    · simp [listU8ToByteArray, out, Slice.from_val, bytesSub.property, VCVio.Algorithms.Keccak.shake128]
    · intro i hi1 hi2
      have hilt : i < buf.val.length := by
        simp [listU8ToByteArray, out, Slice.from_val, bytesSub.property] at hi1; exact hi1
      change (listU8ToByteArray out.val)[i]'(by simp [out, Slice.from_val, bytesSub.property, hilt]) =
        (VCVio.Algorithms.Keccak.shake128 input buf.val.length)[i]'(by simp [hilt])
      unfold VCVio.Algorithms.Keccak.shake128
      rw [squeezeXof_getElem _ 168 buf.val.length i (by decide) hilt]
      simp only [listU8ToByteArray, out, Slice.from_val]
      change (bytesSub.val.map u8ToVcvio).toArray[i]'(by simp [bytesSub.property, hilt]) = _
      simp only [List.getElem_toArray, List.getElem_map]
      simpa using hbytes i hilt

theorem shake128_squeeze_from_squeezing_spec {input : ByteArray} {offset : ℕ}
    {s : ml_dsa.crypto.ShakeState_1} (hinv : Shake128SqueezingInv input offset s) (buf : Slice Std.U8) :
    ∃ (s' : ml_dsa.crypto.ShakeState_1) (out : Slice Std.U8),
      ml_dsa.crypto.ShakeState_1Shake_1168.squeeze s buf = ok (s', fun x => x, out) ∧
      Shake128SqueezingInv input (offset + buf.val.length) s' ∧
      ∃ (hlen : out.val.length = buf.val.length),
      ∀ i (hi : i < buf.val.length),
        u8ToVcvio (out.val[i]'(by rw [hlen]; exact hi)) =
          xofByte (VCVio.Algorithms.Keccak.absorb input 168 0x1f) 168 (offset + i) := by
  obtain ⟨rd, rfl, hrd⟩ := hinv
  obtain ⟨cur', st', bytesSub, hsq, hr', hbytes⟩ :=
    spongeSqueezeVec168_refines (VCVio.Algorithms.Keccak.absorb input 168 0x1f) buf.val.length offset rd.cursor.pos rd.state hrd
  set out := Slice.from bytesSub.val (by rw [bytesSub.property]; exact buf.property)
  refine ⟨ml_dsa.crypto.ShakeState_1.Squeezing { rd with state := st', cursor := cur' }, out, ?_, ⟨_, rfl, hr'⟩,
    ⟨by simp [out, Slice.from_val, bytesSub.property], fun i hi => by
      simp only [out, Slice.from_val]; exact hbytes i hi⟩⟩
  unfold ml_dsa.crypto.ShakeState_1Shake_1168.squeeze SliceU8.Insts.CoreConvertAsMutSliceU8.as_mut
    shake.ShakeReader_1.Insts.DigestXofReader.read
  apply bind_step (rfl : ok (buf, fun s' => s') = ok _)
  apply bind_step (by apply bind_step (with_f1600_3_eq rd.keccak rd.state rd.cursor buf cur' st' bytesSub hsq); rfl)
  rfl

/-- `ShakeStateShake136.squeeze_new` (64-byte output) refines `VCVio.Algorithms.Keccak.shake256 _ 64`. -/
theorem shake256_squeeze_new_64_spec {input : ByteArray} {s : ml_dsa.crypto.ShakeState}
    (hinv : Shake256AbsorbingInv input s) :
    ∃ (out : Array Std.U8 64#usize) (s' : ml_dsa.crypto.ShakeState),
      ml_dsa.crypto.ShakeStateShake136.squeeze_new s = ok (out, s') ∧
      listU8ToByteArray out.val = VCVio.Algorithms.Keccak.shake256 input 64 := by
  let v0 : Array Std.U8 64#usize := Array.repeat 64#usize 0#u8
  have hlen : (Array.to_slice v0).val.length = 64 := by simp [v0, Array.to_slice, Slice.from_val]
  obtain ⟨s', outS, hsq, _, hout⟩ := shake256_squeeze_from_absorbing_spec hinv (Array.to_slice v0)
  have hout_len : outS.val.length = 64 := by
    have := congrArg ByteArray.size hout
    simp [listU8ToByteArray_size] at this; exact this
  refine ⟨v0.from_slice outS, s', ?_, ?_⟩
  · unfold ml_dsa.crypto.ShakeStateShake136.squeeze_new
      Aeneas.Std.Mono.ha_as_mut_slice Array.to_slice_mut
    rw [ha_default_u8_64]; simp [v0, hsq]
  · have hfrom : (v0.from_slice outS).val = outS.val := by
      unfold Array.from_slice
      rw [dite_eq_left (by simpa using hout_len)]; simp [Array.from_val]
    rw [hfrom, hout, hlen]

/-- `ShakeStateShake136.squeeze_new_1` (48-byte output) refines `VCVio.Algorithms.Keccak.shake256 _ 48`. -/
theorem shake256_squeeze_new_48_spec {input : ByteArray} {s : ml_dsa.crypto.ShakeState}
    (hinv : Shake256AbsorbingInv input s) :
    ∃ (out : Array Std.U8 48#usize) (s' : ml_dsa.crypto.ShakeState),
      ml_dsa.crypto.ShakeStateShake136.squeeze_new_1 s = ok (out, s') ∧
      listU8ToByteArray out.val = VCVio.Algorithms.Keccak.shake256 input 48 := by
  let v0 : Array Std.U8 48#usize := Array.repeat 48#usize 0#u8
  have hlen : (Array.to_slice v0).val.length = 48 := by simp [v0, Array.to_slice, Slice.from_val]
  obtain ⟨s', outS, hsq, _, hout⟩ := shake256_squeeze_from_absorbing_spec hinv (Array.to_slice v0)
  have hout_len : outS.val.length = 48 := by
    have := congrArg ByteArray.size hout
    simp [listU8ToByteArray_size] at this; exact this
  refine ⟨v0.from_slice outS, s', ?_, ?_⟩
  · unfold ml_dsa.crypto.ShakeStateShake136.squeeze_new_1
      Aeneas.Std.Mono.ha_as_mut_slice Array.to_slice_mut
    rw [ha_default_u8_48]; simp [v0, hsq]
  · have hfrom : (v0.from_slice outS).val = outS.val := by
      unfold Array.from_slice
      rw [dite_eq_left (by simpa using hout_len)]; simp [Array.from_val]
    rw [hfrom, hout, hlen]

/-- `ml_dsa.MuBuilder.internal tr Mp` is panic-free on all inputs and refines
    `VCVio.Algorithms.Keccak.shake256 (tr ++ concat Mp) 64`. -/
theorem mu_builder_internal_refines_vcvio (tr : Slice Std.U8) (Mp : Slice (Slice Std.U8)) :
    ∃ out : Array Std.U8 64#usize,
      ml_dsa.MuBuilder.internal tr Mp = ok out ∧
      listU8ToByteArray out.val =
        VCVio.Algorithms.Keccak.shake256
          (listU8ToByteArray tr.val ++
            Mp.val.foldl (fun acc m => acc ++ listU8ToByteArray m.val) ByteArray.empty) 64 := by
  have hloop : ∀ (rem : ℕ) (idx : ℕ), rem = Mp.val.length - idx → idx ≤ Mp.val.length →
      ∀ (acc : ByteArray) (h : ml_dsa.crypto.ShakeState),
      Shake256AbsorbingInv acc h →
      ∃ h1, ml_dsa.MuBuilder.internal_loop { slice := Mp, i := idx } h = ok h1 ∧
        Shake256AbsorbingInv
          ((Mp.val.drop idx).foldl (fun a m => a ++ listU8ToByteArray m.val) acc) h1 := by
    intro rem
    induction rem with
    | zero =>
      intro idx hrem hle acc h hinv
      refine ⟨h, ?_, ?_⟩
      · unfold ml_dsa.MuBuilder.internal_loop
        apply loop_step_done
        dsimp only; unfold ml_dsa.MuBuilder.internal_loop.body
        have hnone : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next
            { slice := Mp, i := idx } = ok (none, { slice := Mp, i := idx }) := by
          simp [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next,
            show ¬ idx < Mp.val.length by omega]
        rw [hnone, bind_ok]; rfl
      · rw [List.drop_eq_nil_of_le (by omega)]; exact hinv
    | succ r ih =>
      intro idx hrem hle acc h hinv
      have hilt : idx < Mp.val.length := by omega
      set m := Mp.val[idx]'hilt
      have hnext : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next
          { slice := Mp, i := idx } = ok (some m, { slice := Mp, i := idx + 1 }) := by
        simp [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next, hilt, m]
      obtain ⟨h1, habs, hinv1⟩ := shake256_absorb_spec hinv m
      obtain ⟨h2, hloop', hinv2⟩ := ih (idx + 1) (by omega) (by omega) (acc ++ listU8ToByteArray m.val) h1 hinv1
      refine ⟨h2, ?_, ?_⟩
      · unfold ml_dsa.MuBuilder.internal_loop
        apply loop_step_cont (a' := ({ slice := Mp, i := idx + 1 }, h1))
        · dsimp only; unfold ml_dsa.MuBuilder.internal_loop.body
          apply bind_step hnext; apply bind_step habs; rfl
        · exact hloop'
      · rw [List.drop_eq_getElem_cons hilt, List.foldl_cons]; exact hinv2
  obtain ⟨s0, hdef, hinv0⟩ := shake256_default_spec
  obtain ⟨s1, habs0, hinv1⟩ := shake256_absorb_spec hinv0 tr
  have htr_empty : ByteArray.empty ++ listU8ToByteArray tr.val = listU8ToByteArray tr.val := by
    apply ByteArray.ext; simp
  rw [htr_empty] at hinv1
  obtain ⟨s2, hloop_ok, hinv2⟩ := hloop Mp.val.length 0 (by omega) (Nat.zero_le _) _ s1 hinv1
  have hfold_assoc : ∀ (l : List (Slice Std.U8)) (a b : ByteArray),
      l.foldl (fun acc m => acc ++ listU8ToByteArray m.val) (a ++ b) =
        a ++ l.foldl (fun acc m => acc ++ listU8ToByteArray m.val) b := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro a b
      have hassoc : (a ++ b) ++ listU8ToByteArray x.val = a ++ (b ++ listU8ToByteArray x.val) := by
        apply ByteArray.ext; simp [Array.append_assoc]
      simp only [List.foldl_cons, hassoc]
      exact ih a (b ++ listU8ToByteArray x.val)
  have hacc_eq : (Mp.val.drop 0).foldl (fun acc m => acc ++ listU8ToByteArray m.val) (listU8ToByteArray tr.val) =
      listU8ToByteArray tr.val ++ Mp.val.foldl (fun acc m => acc ++ listU8ToByteArray m.val) ByteArray.empty := by
    rw [List.drop_zero]
    have htr_r : listU8ToByteArray tr.val = listU8ToByteArray tr.val ++ ByteArray.empty := by
      apply ByteArray.ext; simp
    conv_lhs => rw [htr_r]
    exact hfold_assoc Mp.val (listU8ToByteArray tr.val) ByteArray.empty
  rw [hacc_eq] at hinv2
  obtain ⟨out, _, hsq, hout⟩ := shake256_squeeze_new_64_spec hinv2
  refine ⟨out, ?_, hout⟩
  unfold ml_dsa.MuBuilder.internal SharedSliceSharedSliceU8.Insts.CoreIterTraitsCollectIntoIterator.into_iter
  simp only [hdef, bind_ok, habs0, hloop_ok, hsq]; rfl

end MlDsaExtracted.ShakeSpec
