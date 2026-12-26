/-
Headline binary-level correctness and constant-time leakage trace proofs for
RustCrypto `slh_dsa::SigningKey::<Shake128s>::ct_eq` (`slhdsa_rustcrypto_sk_ct_eq`).

Proves:
  * `sk_ct_eq_trace`: traced execution (`CtTrace.runTrace`) returns with exact byte-level
    64-byte equality result, full callee-saved register & memory framing, AND an exact
    public-address-only architectural leakage trace `publicTrace F A B ret`.
  * `sk_ct_eq_correct`: functional correctness & framing under Janus `Program.run`.
  * `ct_trace_eq`: binary-level constant-time trace equality — for ANY two secret
    `SigningKey<Shake128s>` input pairs at identical public addresses `(F, A, B, ret)`,
    executing the compiled RustCrypto `slh-dsa` ELF produces identical architectural
    leakage traces (`tr₁ = tr₂`).
-/
import SlhDsaRustCrypto.Sound

namespace SlhDsaRustCrypto
open Janus.Amd64
open Janus.Arm64.Memory
open SlhDsaRustCrypto.CtTrace

/-! ## Concrete symbolic run on the real ELF bytes -/

/-- Offset of the final `ret` instruction in `slhdsa_rustcrypto_sk_ct_eq`. -/
def retOff : Nat := 277

/-- Symbolic execution of all 81 straight-line instructions before `ret`. -/
def symRes : Option (Sym × List LeakTpl) := runSym retOff 100 0 symEntry

/-- Boolean verification of the symbolic result:
    `sp = 16`, `rbx` restored, callee-saved regs untouched, and `rax` has the exact
    4-pair constant-time comparison structure. -/
def pairExpr (hi1 hi2 : E) (i j : Nat) : E :=
  E.cmov32 false
    (E.xor16
      (E.zext8
        (E.cmov64 true (E.xor64 (.lit 0) (.lit 0)) 64 (.lit 0)
          (E.zext8
            (E.cmov64 true (E.xor64 (.wordA j) (.wordB j)) 64 (.lit 0)
              (E.zext8
                (E.cmov64 true (E.xor64 (.wordA i) (.wordB i)) 64 (.lit 0)
                  (E.merge16 hi1 (.lit 1))))))))
      (E.merge16 hi2 (.lit 1)))
    16 (E.merge16 hi2 (.lit 1)) (.lit 0)

def checkFinal (st : Sym) : Bool :=
  st.sp == 16 &&
  st.R 3 == .reg0 3 &&
  st.R 5 == .reg0 5 &&
  st.R 12 == .reg0 12 &&
  st.R 13 == .reg0 13 &&
  st.R 14 == .reg0 14 &&
  st.R 15 == .reg0 15 &&
  (match st.R 0 with
   | .zext8 (.and32 (.and32 p3 p2) (.and32 p1 p0)) =>
     (match p0, p1, p2, p3 with
      | .cmov32 false (.xor16 (.zext8 (.cmov64 true (.xor64 (.lit 0) (.lit 0)) 64 (.lit 0)
          (.zext8 (.cmov64 true (.xor64 (.wordA 1) (.wordB 1)) 64 (.lit 0)
            (.zext8 (.cmov64 true (.xor64 (.wordA 0) (.wordB 0)) 64 (.lit 0)
              (.merge16 _ (.lit 1)))))))) (.merge16 hi0 (.lit 1))) 16 (.merge16 hi0' (.lit 1)) (.lit 0),
        .cmov32 false (.xor16 (.zext8 (.cmov64 true (.xor64 (.lit 0) (.lit 0)) 64 (.lit 0)
          (.zext8 (.cmov64 true (.xor64 (.wordA 3) (.wordB 3)) 64 (.lit 0)
            (.zext8 (.cmov64 true (.xor64 (.wordA 2) (.wordB 2)) 64 (.lit 0)
              (.merge16 _ (.lit 1)))))))) (.merge16 hi1 (.lit 1))) 16 (.merge16 hi1' (.lit 1)) (.lit 0),
        .cmov32 false (.xor16 (.zext8 (.cmov64 true (.xor64 (.lit 0) (.lit 0)) 64 (.lit 0)
          (.zext8 (.cmov64 true (.xor64 (.wordA 5) (.wordB 5)) 64 (.lit 0)
            (.zext8 (.cmov64 true (.xor64 (.wordA 4) (.wordB 4)) 64 (.lit 0)
              (.merge16 _ (.lit 1)))))))) (.merge16 hi2 (.lit 1))) 16 (.merge16 hi2' (.lit 1)) (.lit 0),
        .cmov32 false (.xor16 (.zext8 (.cmov64 true (.xor64 (.lit 0) (.lit 0)) 64 (.lit 0)
          (.zext8 (.cmov64 true (.xor64 (.wordA 7) (.wordB 7)) 64 (.lit 0)
            (.zext8 (.cmov64 true (.xor64 (.wordA 6) (.wordB 6)) 64 (.lit 0)
              (.merge16 _ (.lit 1)))))))) (.merge16 hi3 (.lit 1))) 16 (.merge16 hi3' (.lit 1)) (.lit 0) =>
        hi0 == hi0' && hi1 == hi1' && hi2 == hi2' && hi3 == hi3'
      | _, _, _, _ => false)
   | _ => false)

def checkSym : Bool :=
  match symRes with
  | some (st, _) => checkFinal st
  | none => false

set_option maxRecDepth 200000 in
theorem checkSym_ok : checkSym = true := by decide +kernel

/-- The public-only leakage template list extracted from the ELF bytes. -/
def symTraceTpls : List LeakTpl :=
  match symRes with
  | some (_, tr) => tr
  | none => []

/-- The exact architectural leakage event of the final `ret` instruction. -/
def retLeak (F ret : Nat) : LeakEvent :=
  { rip := BitVec.ofNat 64 (base + retOff)
    memReads := [(F + 16, 8)]
    branchTaken := some true
    branchTarget := some ret }

/-- The complete architectural leakage trace of `slhdsa_rustcrypto_sk_ct_eq`:
    strictly a function of public addresses `(F, A, B, ret)` and the ELF code bytes,
    independent of all secret key bytes! -/
def publicTrace (F A B ret : Nat) : List LeakEvent :=
  symTraceTpls.map (LeakTpl.eval F A B) ++ [retLeak F ret]

/-! ## Algebraic correctness of the 4-pair constant-time comparison expression -/

theorem zext8_merge16_one (v : W64) :
    (((v &&& ~~~(BitVec.allOnes 16).setWidth 64) ||| ((1 : W64).setWidth 16).setWidth 64).setWidth 8).setWidth 64 = (1 : W64) := by
  ext i hi
  by_cases h8 : i < 8 <;> simp

theorem setWidth16_merge16_one (v : W64) :
    ((v &&& ~~~(BitVec.allOnes 16).setWidth 64) ||| ((1 : W64).setWidth 16).setWidth 64).setWidth 16 = (1 : BitVec 16) := by
  ext i hi
  simp

theorem xor_eq_zero_iff (a b : W64) : (a ^^^ b = 0) ↔ a = b := by
  constructor
  · intro h
    have : a ^^^ b ^^^ b = 0 ^^^ b := congrArg (· ^^^ b) h
    simpa [BitVec.xor_assoc, BitVec.xor_self] using this
  · intro h; subst h; exact BitVec.xor_self

theorem pairExpr_eval (c : Ctx) (hi1 hi2 : E) (i j : Nat) :
    ((pairExpr hi1 hi2 i j).eval c).setWidth 8 =
      if Spec.wordAt c.m0 c.A i == Spec.wordAt c.m0 c.B i &&
         Spec.wordAt c.m0 c.A j == Spec.wordAt c.m0 c.B j
      then (1 : BitVec 8) else 0 := by
  have hnot0 : (!decide (0#64 = 0)) = false := by decide
  have hz0 : (((0 : W64).setWidth 8).setWidth 64) = (0 : W64) := by decide
  have hz1 : (((1 : W64).setWidth 8).setWidth 64) = (1 : W64) := by decide
  have h0eq : decide ((((0 : W64) &&& ~~~(BitVec.allOnes 16).setWidth 64) |||
      ((0 : W64).setWidth 16 ^^^ (1 : BitVec 16)).setWidth 64).setWidth 16 = 0) = false := by decide
  unfold pairExpr
  simp only [E.eval, BitVec.setWidth_eq, BitVec.xor_self, hnot0, Bool.false_eq_true, ↓reduceIte,
    setWidth16_merge16_one]
  by_cases hi : Spec.wordAt c.m0 c.A i = Spec.wordAt c.m0 c.B i
  · by_cases hj : Spec.wordAt c.m0 c.A j = Spec.wordAt c.m0 c.B j
    · simp only [hi, hj, BitVec.xor_self, hnot0, beq_self_eq_true, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte, zext8_merge16_one, hz1]
      ext k hk; simp
    · have hxj : Spec.wordAt c.m0 c.A j ^^^ Spec.wordAt c.m0 c.B j ≠ 0 :=
        fun h => hj ((xor_eq_zero_iff _ _).mp h)
      have hne : (Spec.wordAt c.m0 c.A j == Spec.wordAt c.m0 c.B j) = false := beq_false_of_ne hj
      have hnotj : (!decide (Spec.wordAt c.m0 c.A j ^^^ Spec.wordAt c.m0 c.B j = 0)) = true :=
        by rw [decide_eq_false hxj]; rfl
      simp only [hi, hnotj, hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hz0, h0eq]
      decide
  · have hxi : Spec.wordAt c.m0 c.A i ^^^ Spec.wordAt c.m0 c.B i ≠ 0 :=
      fun h => hi ((xor_eq_zero_iff _ _).mp h)
    have hne : (Spec.wordAt c.m0 c.A i == Spec.wordAt c.m0 c.B i) = false := beq_false_of_ne hi
    have hnoti : (!decide (Spec.wordAt c.m0 c.A i ^^^ Spec.wordAt c.m0 c.B i = 0)) = true :=
      by rw [decide_eq_false hxi]; rfl
    simp only [hnoti, hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hz0]
    by_cases hj : Spec.wordAt c.m0 c.A j = Spec.wordAt c.m0 c.B j
    · simp only [hj, BitVec.xor_self, hnot0, Bool.false_eq_true, ↓reduceIte, hz0, h0eq]
      decide
    · have hxj : Spec.wordAt c.m0 c.A j ^^^ Spec.wordAt c.m0 c.B j ≠ 0 :=
        fun h => hj ((xor_eq_zero_iff _ _).mp h)
      have hnotj : (!decide (Spec.wordAt c.m0 c.A j ^^^ Spec.wordAt c.m0 c.B j = 0)) = true :=
        by rw [decide_eq_false hxj]; rfl
      simp only [hnotj, Bool.false_eq_true, ↓reduceIte, hz0, h0eq]
      decide

theorem zext8_and32_four (e0 e1 e2 e3 : W64) (b0 b1 b2 b3 : Bool)
    (h0 : e0.setWidth 8 = if b0 then 1 else 0)
    (h1 : e1.setWidth 8 = if b1 then 1 else 0)
    (h2 : e2.setWidth 8 = if b2 then 1 else 0)
    (h3 : e3.setWidth 8 = if b3 then 1 else 0) :
    ((((((e3.setWidth 32 &&& e2.setWidth 32).setWidth 64).setWidth 32 &&&
        ((e1.setWidth 32 &&& e0.setWidth 32).setWidth 64).setWidth 32).setWidth 64).setWidth 8).setWidth 64) =
    if (b0 && b1 && b2 && b3) then (1 : W64) else 0 := by
  have h8 : (((((e3.setWidth 32 &&& e2.setWidth 32).setWidth 64).setWidth 32 &&&
        ((e1.setWidth 32 &&& e0.setWidth 32).setWidth 64).setWidth 32).setWidth 64).setWidth 8) =
      (e3.setWidth 8 &&& e2.setWidth 8 &&& (e1.setWidth 8 &&& e0.setWidth 8)) := by
    ext k hk; simp
  rw [h8, h0, h1, h2, h3]
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

theorem final_rax_eval (c : Ctx) {st : Sym} (hchk : checkFinal st = true) :
    (st.R 0).eval c = if Spec.skWordsEq (Spec.wordAt c.m0 c.A) (Spec.wordAt c.m0 c.B) then 1 else 0 := by
  unfold checkFinal at hchk
  simp only [Bool.and_eq_true] at hchk
  have h0 := hchk.2
  cases hr0 : st.R 0 with
  | zext8 inner =>
    rw [hr0] at h0
    cases inner with
    | and32 lhs rhs =>
      cases lhs with
      | and32 p3 p2 =>
        cases rhs with
        | and32 p1 p0 =>
          dsimp only at h0
          split at h0
          · rename_i a0 hi0 hi0' a1 hi1 hi1' a2 hi2 hi2' a3 hi3 hi3'
            simp only [Bool.and_eq_true, beq_iff_eq] at h0
            obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h0
            have hp0 := pairExpr_eval c a0 hi0 0 1
            have hp1 := pairExpr_eval c a1 hi1 2 3
            have hp2 := pairExpr_eval c a2 hi2 4 5
            have hp3 := pairExpr_eval c a3 hi3 6 7
            have h4 := zext8_and32_four _ _ _ _ _ _ _ _ hp0 hp1 hp2 hp3
            change (((((((pairExpr a3 hi3 6 7).eval c).setWidth 32 &&& ((pairExpr a2 hi2 4 5).eval c).setWidth 32).setWidth 64).setWidth 32 &&&
              ((((pairExpr a1 hi1 2 3).eval c).setWidth 32 &&& ((pairExpr a0 hi0 0 1).eval c).setWidth 32).setWidth 64).setWidth 32).setWidth 64).setWidth 8).setWidth 64 = _
            rw [h4]
            have hall :
                ((Spec.wordAt c.m0 c.A 0 == Spec.wordAt c.m0 c.B 0 && Spec.wordAt c.m0 c.A 1 == Spec.wordAt c.m0 c.B 1) &&
                 (Spec.wordAt c.m0 c.A 2 == Spec.wordAt c.m0 c.B 2 && Spec.wordAt c.m0 c.A 3 == Spec.wordAt c.m0 c.B 3) &&
                 (Spec.wordAt c.m0 c.A 4 == Spec.wordAt c.m0 c.B 4 && Spec.wordAt c.m0 c.A 5 == Spec.wordAt c.m0 c.B 5) &&
                 (Spec.wordAt c.m0 c.A 6 == Spec.wordAt c.m0 c.B 6 && Spec.wordAt c.m0 c.A 7 == Spec.wordAt c.m0 c.B 7)) =
                Spec.skWordsEq (Spec.wordAt c.m0 c.A) (Spec.wordAt c.m0 c.B) := by
              simp only [Spec.skWordsEq, Spec.skWords, List.range_succ, List.range_zero, List.all_append,
                List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.and_assoc]
            rw [hall]
          · cases h0
        | _ => cases h0
      | _ => cases h0
    | _ => cases h0
  | _ => rw [hr0] at h0; cases h0

/-! ## Final `ret` step -/

theorem ret_decode : decode (window retOff) = some (.ret 0, 1) := by decide +kernel

theorem step_ret_trace (s : State) (F ret : Nat)
    (hF : F + 24 ≤ 2 ^ 48) (hrip : s.rip = BitVec.ofNat 64 (base + retOff))
    (hrsp : s.regs 4 = BitVec.ofNat 64 (F + 16))
    (hacc : s.mem.accessible (F + 16) 8 false = true)
    (hval : s.mem.readLE (F + 16) 8 = ret) (hret47 : ret < 2 ^ 47) :
    stepTrace (window retOff) s =
      .ok ((s.setReg 4 (BitVec.ofNat 64 (F + 24))).setRip (BitVec.ofNat 64 ret), retLeak F ret) := by
  have hrsp_nat : (s.regs 4).toNat = F + 16 := by
    rw [hrsp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : F + 16 < 2 ^ 64)]
  have hsp24 : s.regs 4 + BitVec.ofNat 64 (8 + 0) = BitVec.ofNat 64 (F + 24) := by
    rw [hrsp]; apply BitVec.eq_of_toNat_eq
    have h8 : (BitVec.ofNat 64 (8 + 0)).toNat = 8 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h8]
    rw [Nat.mod_eq_of_lt (by omega : F + 16 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : F + 24 < 2 ^ 64)]
  have hload : Janus.Amd64.load s.mem (F + 16) 8 = .ok ret := by
    simp [Janus.Amd64.load, hacc, hval]
  have hlt : (BitVec.ofNat 64 ret).toNat < 2 ^ 47 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ret < 2 ^ 64)]; exact hret47
  rw [stepTrace_of_decode ret_decode]
  simp only [exec, hrsp_nat, hload, branchTo, hlt, ↓reduceIte, hsp24, Except.map,
    instrLeak, hrip, hval, retLeak]

/-! ## Headline theorems -/

/-- Full traced correctness theorem for RustCrypto `slh_dsa::SigningKey::<Shake128s>::ct_eq`:
    proves exact 64-byte equality result, ABI register/stack/memory framing, AND exact
    public-address-only architectural leakage trace `publicTrace F A B ret`. -/
theorem sk_ct_eq_trace (s0 : State) (F A B : Nat) (hS : Setup F A B s0.mem)
    (hrip : s0.rip = BitVec.ofNat 64 base)
    (hrsp : s0.regs 4 = BitVec.ofNat 64 (F + 16))
    (hrdi : s0.regs 7 = BitVec.ofNat 64 A)
    (hrsi : s0.regs 6 = BitVec.ofNat 64 B)
    (hret : OutCode (s0.mem.readLE (F + 16) 8))
    (hret47 : s0.mem.readLE (F + 16) 8 < 2 ^ 47) :
    ∃ n s',
      runTrace (program.withExit (s0.mem.readLE (F + 16) 8)) n s0 =
        .ok (.returned s', publicTrace F A B (s0.mem.readLE (F + 16) 8)) ∧
      s'.regs 0 = Spec.skBytesEq (fun i => s0.mem.bytes (A + i)) (fun i => s0.mem.bytes (B + i)) ∧
      s'.rip = BitVec.ofNat 64 (s0.mem.readLE (F + 16) 8) ∧
      s'.regs 4 = BitVec.ofNat 64 (F + 24) ∧
      (∀ r, r ∈ [3, 5, 12, 13, 14, 15] → s'.regs r = s0.regs r) ∧
      (∀ a, ¬ inF F a → s'.mem.bytes a = s0.mem.bytes a) ∧
      s'.mem.regions = s0.mem.regions := by
  have hchk := checkSym_ok
  unfold checkSym at hchk
  cases hres : symRes with
  | none => rw [hres] at hchk; cases hchk
  | some p =>
    rcases p with ⟨stEnd, tr⟩
    rw [hres] at hchk
    let ret := s0.mem.readLE (F + 16) 8
    let c : Ctx := { F := F, A := A, B := B, m0 := s0.mem, r0 := s0.regs }
    have hrep0 : Rep c symEntry s0 := by
      refine ⟨fun r _ => ?_, hrsp, Or.inr rfl, (fun _ h => by cases h), (fun h => by cases h),
        (fun h => absurd rfl h), (fun _ _ => rfl), rfl⟩
      simp only [symEntry]
      split
      · subst r; exact hrdi
      · split
        · subst r; exact hrsi
        · rfl
    obtain ⟨k1, s1, hst1, hrep1, hrip1⟩ :=
      runSym_sound (c := c) hS hret 100 0 symEntry stEnd tr s0 hres hrep0 (by simpa using hrip)
    have hchk' := hchk
    unfold checkFinal at hchk'
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk'
    obtain ⟨⟨⟨⟨⟨⟨⟨hsp16, hr3⟩, hr5⟩, hr12⟩, hr13⟩, hr14⟩, hr15⟩, _⟩ := hchk'
    have hrsp1 : s1.regs 4 = BitVec.ofNat 64 (F + 16) := by rw [hrep1.rsp, hsp16]
    have hacc : s1.mem.accessible (F + 16) 8 false = true := by
      rw [accessible_congr hrep1.regions]
      exact accessible_mono _ (accessible_read_of_write _ hS.fr) (by omega) (by omega)
    have hretEq : s1.mem.readLE (F + 16) 8 = ret :=
      readLE_congr_outside hrep1.out (Or.inl (show c.F + 16 ≤ F + 16 by dsimp [c]; omega))
    have hretStep := step_ret_trace s1 F ret hS.bounds.1 hrip1 hrsp1 hacc hretEq hret47
    have hretOffLt : retOff < codeLen := by decide
    have hne : s1.rip.toNat ≠ (program.withExit ret).exitAddr := by
      rw [hrip1]; exact rip_ne_exit hret hretOffLt
    have hfetch : (program.withExit ret).fetch s1.rip.toNat = some (window retOff) := by
      have hbase : base + codeLen < 2 ^ 64 := by decide
      rw [hrip1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base + retOff < 2 ^ 64)]
      exact fetch_withExit hretOffLt
    have hstAll := hst1.trans (StepsTrace.single hne (stubAt_none ret _) hfetch hretStep)
    have hexit : ((s1.setReg 4 (BitVec.ofNat 64 (F + 24))).setRip (BitVec.ofNat 64 ret)).rip.toNat =
        (program.withExit ret).exitAddr := by
      simp only [State.setRip, Program.withExit, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega : ret < 2 ^ 64)
    have htrEq : tr.map (LeakTpl.eval F A B) ++ [retLeak F ret] = publicTrace F A B ret := by
      unfold publicTrace symTraceTpls
      rw [hres]
    refine ⟨k1 + 1 + 1, (s1.setReg 4 (BitVec.ofNat 64 (F + 24))).setRip (BitVec.ofNat 64 ret), ?_, ?_, rfl, ?_, ?_, hrep1.out, hrep1.regions⟩
    · rw [← htrEq]
      exact runTrace_steps_exit hstAll hexit
    · simp only [State.setRip, State.setReg, show (0 : Nat) ≠ 4 by decide, ↓reduceIte]
      rw [hrep1.reg 0 ⟨by omega, by omega⟩, final_rax_eval c hchk, Spec.skWordsEq_iff_skBytesEq]
    · simp [State.setRip, State.setReg]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [State.setRip, State.setReg, show (3 : Nat) ≠ 4 by decide, ↓reduceIte]
        rw [hrep1.reg 3 okR_3, hr3]; rfl
      · simp only [State.setRip, State.setReg, show (5 : Nat) ≠ 4 by decide, ↓reduceIte]
        rw [hrep1.reg 5 ⟨by omega, by omega⟩, hr5]; rfl
      · simp only [State.setRip, State.setReg, show (12 : Nat) ≠ 4 by decide, ↓reduceIte]
        rw [hrep1.reg 12 ⟨by omega, by omega⟩, hr12]; rfl
      · simp only [State.setRip, State.setReg, show (13 : Nat) ≠ 4 by decide, ↓reduceIte]
        rw [hrep1.reg 13 ⟨by omega, by omega⟩, hr13]; rfl
      · simp only [State.setRip, State.setReg, show (14 : Nat) ≠ 4 by decide, ↓reduceIte]
        rw [hrep1.reg 14 ⟨by omega, by omega⟩, hr14]; rfl
      · simp only [State.setRip, State.setReg, show (15 : Nat) ≠ 4 by decide, ↓reduceIte]
        rw [hrep1.reg 15 ⟨by omega, by omega⟩, hr15]; rfl

/-- **Headline functional correctness theorem for RustCrypto `slh-dsa` ELF**:
    `slhdsa_rustcrypto_sk_ct_eq` (`slh_dsa::SigningKey::<Shake128s>::ct_eq`) returns `1` iff
    all 64 bytes of the two signing keys at `A` and `B` are equal and `0` otherwise,
    restores `rsp` and all System V callee-saved registers, and modifies no byte outside the
    stack frame `[F, F + 24)`. -/
theorem sk_ct_eq_correct (s0 : State) (F A B : Nat) (hS : Setup F A B s0.mem)
    (hrip : s0.rip = BitVec.ofNat 64 base)
    (hrsp : s0.regs 4 = BitVec.ofNat 64 (F + 16))
    (hrdi : s0.regs 7 = BitVec.ofNat 64 A)
    (hrsi : s0.regs 6 = BitVec.ofNat 64 B)
    (hret : OutCode (s0.mem.readLE (F + 16) 8))
    (hret47 : s0.mem.readLE (F + 16) 8 < 2 ^ 47) :
    ∃ n s',
      (program.withExit (s0.mem.readLE (F + 16) 8)).run n s0 = .ok (.returned s') ∧
      s'.regs 0 = Spec.skBytesEq (fun i => s0.mem.bytes (A + i)) (fun i => s0.mem.bytes (B + i)) ∧
      s'.rip = BitVec.ofNat 64 (s0.mem.readLE (F + 16) 8) ∧
      s'.regs 4 = BitVec.ofNat 64 (F + 24) ∧
      (∀ r, r ∈ [3, 5, 12, 13, 14, 15] → s'.regs r = s0.regs r) ∧
      (∀ a, ¬ inF F a → s'.mem.bytes a = s0.mem.bytes a) ∧
      s'.mem.regions = s0.mem.regions := by
  obtain ⟨n, s', htr, hrax, hrip', hrsp', hcs, hout, hreg⟩ :=
    sk_ct_eq_trace s0 F A B hS hrip hrsp hrdi hrsi hret hret47
  have hrun : (program.withExit (s0.mem.readLE (F + 16) 8)).run n s0 = .ok (.returned s') := by
    rw [← runTrace_agrees_with_run, htr]; rfl
  exact ⟨n, s', hrun, hrax, hrip', hrsp', hcs, hout, hreg⟩

/-- **Headline binary-level constant-time trace equality theorem**:
    For ANY two initial machine states `s₁, s₂` with identical public inputs/addresses
    `(F, A, B, ret)` and arbitrary (possibly completely different) secret `SigningKey<Shake128s>`
    bytes in `[A, A + 64)` and `[B, B + 64)`, executing the compiled RustCrypto `slh-dsa`
    ELF kernel under `CtTrace.runTrace` produces **identical architectural leakage traces**
    (`tr₁ = tr₂`): identical `rip` sequence, identical memory read/write addresses and widths,
    identical shift counts (none), and identical branch outcomes/targets. -/
theorem ct_trace_eq (s₁ s₂ : State) (F A B ret : Nat)
    (hS₁ : Setup F A B s₁.mem) (hS₂ : Setup F A B s₂.mem)
    (hrip₁ : s₁.rip = BitVec.ofNat 64 base) (hrip₂ : s₂.rip = BitVec.ofNat 64 base)
    (hrsp₁ : s₁.regs 4 = BitVec.ofNat 64 (F + 16)) (hrsp₂ : s₂.regs 4 = BitVec.ofNat 64 (F + 16))
    (hrdi₁ : s₁.regs 7 = BitVec.ofNat 64 A) (hrdi₂ : s₂.regs 7 = BitVec.ofNat 64 A)
    (hrsi₁ : s₁.regs 6 = BitVec.ofNat 64 B) (hrsi₂ : s₂.regs 6 = BitVec.ofNat 64 B)
    (hret₁ : s₁.mem.readLE (F + 16) 8 = ret) (hret₂ : s₂.mem.readLE (F + 16) 8 = ret)
    (hretOut : OutCode ret) (hret47 : ret < 2 ^ 47) :
    ∃ n₁ n₂ s₁' s₂' tr₁ tr₂,
      runTrace (program.withExit ret) n₁ s₁ = .ok (.returned s₁', tr₁) ∧
      runTrace (program.withExit ret) n₂ s₂ = .ok (.returned s₂', tr₂) ∧
      tr₁ = tr₂ := by
  obtain ⟨n₁, s₁', htr₁, -⟩ :=
    sk_ct_eq_trace s₁ F A B hS₁ hrip₁ hrsp₁ hrdi₁ hrsi₁ (hret₁ ▸ hretOut) (hret₁ ▸ hret47)
  obtain ⟨n₂, s₂', htr₂, -⟩ :=
    sk_ct_eq_trace s₂ F A B hS₂ hrip₂ hrsp₂ hrdi₂ hrsi₂ (hret₂ ▸ hretOut) (hret₂ ▸ hret47)
  rw [hret₁] at htr₁
  rw [hret₂] at htr₂
  exact ⟨n₁, n₂, s₁', s₂', publicTrace F A B ret, publicTrace F A B ret, htr₁, htr₂, rfl⟩

end SlhDsaRustCrypto
