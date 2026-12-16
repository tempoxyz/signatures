/-
Soundness of the abstract interpreter (runA) against the Janus x86-64 semantics.

G.eval maps abstract general-register values to 64-bit words, E.eval (Expr.lean) maps the
abstract ZMM lane expressions, and Rep ties an abstract state to a concrete Janus State.
aexec_sound proves one accepted instruction (every Op form) against Janus exec; runA_sound lifts
it to a run: a successful abstract run from code offset pc to stop is a sequence of real
Program.Steps of program.withExit ret ending at stop in a state that Rep relates to the result.
-/
import KeccakAvx.Machine
import KeccakAvx.Regs
import Janus.Arm64.MemoryLemmas

namespace KeccakAvx
open Janus.Amd64
open Janus.Arm64 (elem ofElems)
open Janus.Arm64.Memory

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Evaluation of abstract GP values -/

def G.eval (env : Nat → W) (P B : Nat) : G → W
  | .v n => env n
  | .lit n => BitVec.ofNat 64 n
  | .ptr p off => BitVec.ofNat 64 ((if p = 0 then P else B) + off)
  | .lo n b => (env n &&& ~~~(BitVec.allOnes 8).setWidth 64) ||| BitVec.ofNat 64 (b % 256)

/-! ## Concrete context and representation -/

structure Ctx where
  /-- Address of the 25-word state buffer (pointer 0, read-write). -/
  P : Nat
  /-- Address of the current 136-byte block (pointer 1, read-only). -/
  B : Nat
  /-- The memory the run starts from (only the state buffer may differ from it). -/
  m0 : Memory
  /-- Values of the expression variables (shared by E.eval and G.eval). -/
  env : Nat → W
  /-- The stack pointer (never written by an accepted instruction). -/
  sp : W

/-- A round-constant load at address a with value w. -/
def RcOk (c : Ctx) (a : Nat) (w : W) : Prop :=
  c.m0.accessible a 8 false = true ∧ (a + 8 ≤ c.P ∨ c.P + 200 ≤ a) ∧
    w = BitVec.ofNat 64 (c.m0.readLE a 8)

structure WF (cfg : Cfg) (c : Ctx) : Prop where
  acP : c.m0.accessible c.P 200 true = true
  acB : c.m0.accessible c.B 136 false = true
  bP : c.P + 224 ≤ 2 ^ 47
  bB : c.B + 184 ≤ 2 ^ 47
  disjPB : c.P + 200 ≤ c.B ∨ c.B + 136 ≤ c.P
  acRo : c.m0.accessible rodataBase rodataLen false = true
  disjPRo : c.P + 200 ≤ rodataBase ∨ rodataBase + rodataLen ≤ c.P
  roOk : ∀ i, i < rodataLen → (c.m0.bytes (rodataBase + i)).toNat = rodata.getD i 0
  blk : ∀ i, i < 17 → c.env (cfg.bv + i) = BitVec.ofNat 64 (c.m0.readLE (c.B + 8 * i) 8)
  rc0 : cfg.rcOn = true → RcOk c (((c.env cfg.rcv).toNat + rcDisp0) % 2 ^ 64) (c.env cfg.rcVar0)
  rc1 : cfg.rcOn = true → RcOk c (((c.env cfg.rcv).toNat + rcDisp1) % 2 ^ 64) (c.env cfg.rcVar1)

structure Rep (c : Ctx) (A : Abs) (s : State) : Prop where
  reg : ∀ r, r < 16 → r ≠ 4 → s.regs r = (A.R r).eval c.env c.P c.B
  rsp : s.regs 4 = c.sp
  zmm : ∀ r j, r < 32 → j < 8 → elem (s.zmm r) 64 j = ((A.Z r j).eval c.env).toNat
  kmask : ∀ k m, A.K k = some m → ∀ j, j < 8 → ExecEVEX.kb s k j = bit m j
  buf : ∀ i, i < 25 → BitVec.ofNat 64 (s.mem.readLE (c.P + 8 * i) 8) = (A.M i).eval c.env
  out : ∀ a, (a < c.P ∨ c.P + 200 ≤ a) → s.mem.bytes a = c.m0.bytes a
  regions : s.mem.regions = c.m0.regions

/-! ## Small facts -/

theorem readLE8_lt (m : Memory) (a : Nat) : m.readLE a 8 < 2 ^ 64 := readLE_lt m a 8

theorem toNat_ofNat_readLE (m : Memory) (a : Nat) :
    (BitVec.ofNat 64 (m.readLE a 8)).toNat = m.readLE a 8 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (readLE8_lt m a)]

theorem lane_eq_of_ofNat {x : Nat} {w : W} (hx : x < 2 ^ 64) (h : BitVec.ofNat 64 x = w) :
    x = w.toNat := by
  rw [← h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

theorem allN_of {n : Nat} {p : Nat → Bool} (h : ∀ i, i < n → p i = true) : ExecSSE.allN n p = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ExecSSE.allN, Bool.and_eq_true]
    exact ⟨ih (fun i hi => h i (by omega)), h n (by omega)⟩

theorem all8_spec {f : Nat → Option E} {z : Nat → E} (h : all8 f = some z) :
    ∀ j, j < 8 → f j = some (z j) := by
  unfold all8 at h
  split at h
  · rename_i a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4 h5 h6 h7
    cases h
    intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [*]
  · cases h

theorem Rep.readLE_out {c : Ctx} {A : Abs} {s : State} (hr : Rep c A s) {a n : Nat}
    (h : a + n ≤ c.P ∨ c.P + 200 ≤ a) : s.mem.readLE a n = c.m0.readLE a n :=
  readLE_congr (fun i hi => hr.out _ (by omega))

theorem Rep.acc {c : Ctx} {A : Abs} {s : State} (hr : Rep c A s) (a n : Nat) (w : Bool) :
    s.mem.accessible a n w = c.m0.accessible a n w := accessible_congr hr.regions a n w

theorem roLE_eq {m : Memory} (h : ∀ i, i < rodataLen → (m.bytes (rodataBase + i)).toNat = rodata.getD i 0) :
    ∀ n o, o + n ≤ rodataLen → m.readLE (rodataBase + o) n = roLE o n
  | 0, o, _ => rfl
  | n + 1, o, hb => by
    rw [readLE_succ, roLE, h o (by omega), show rodataBase + o + 1 = rodataBase + (o + 1) by omega,
      roLE_eq h n (o + 1) (by omega)]


theorem kb_congr {s t : State} (h : t.kreg = s.kreg) (k j : Nat) :
    ExecEVEX.kb t k j = ExecEVEX.kb s k j := by
  simp only [ExecEVEX.kb, h]

theorem Rep.vec {c : Ctx} {A : Abs} {s t : State} (hr : Rep c A s) (Z' : Nat → Nat → E)
    (hregs : t.regs = s.regs) (hk : t.kreg = s.kreg) (hm : t.mem = s.mem)
    (hz : ∀ r j, r < 32 → j < 8 → elem (t.zmm r) 64 j = ((Z' r j).eval c.env).toNat) :
    Rep c { A with Z := Z' } t := by
  refine ⟨fun r h1 h2 => ?_, ?_, hz, fun k m hm' j hj => ?_, fun i hi => ?_, fun a ha => ?_, ?_⟩
  · rw [hregs]; exact hr.reg r h1 h2
  · rw [hregs]; exact hr.rsp
  · rw [kb_congr hk]; exact hr.kmask k m hm' j hj
  · rw [hm]; exact hr.buf i hi
  · rw [hm]; exact hr.out a ha
  · rw [hm]; exact hr.regions

theorem Rep.vecUpd {c : Ctx} {A : Abs} {s t : State} (hr : Rep c A s) (d : Nat) (z : Nat → E)
    (hregs : t.regs = s.regs) (hk : t.kreg = s.kreg) (hm : t.mem = s.mem)
    (hd : ∀ j, j < 8 → elem (t.zmm d) 64 j = ((z j).eval c.env).toNat)
    (ho : ∀ r, r ≠ d → t.zmm r = s.zmm r) :
    Rep c { A with Z := upd A.Z d z } t := by
  refine hr.vec _ hregs hk hm fun r j hr32 hj => ?_
  simp only [upd]
  split
  · subst r; exact hd j hj
  · rw [ho r (by assumption)]; exact hr.zmm r j hr32 hj

theorem Rep.gpr {c : Ctx} {A : Abs} {s t : State} (hr : Rep c A s) (d : Nat) (g : G) (hd : d ≠ 4)
    (hregs : t.regs = fun i => if i = d then g.eval c.env c.P c.B else s.regs i)
    (hz : ∀ r, t.zmm r = s.zmm r) (hk : t.kreg = s.kreg) (hm : t.mem = s.mem) :
    Rep c { A with R := upd A.R d g } t := by
  refine ⟨fun r h1 h2 => ?_, ?_, fun r j h1 h2 => ?_, fun k m hm' j hj => ?_, fun i hi => ?_,
    fun a ha => ?_, ?_⟩
  · rw [hregs]; simp only [upd]; split
    · rfl
    · exact hr.reg r h1 h2
  · rw [hregs]; show (if (4:Nat) = d then _ else _) = _; rw [if_neg (by omega)]; exact hr.rsp
  · rw [hz]; exact hr.zmm r j h1 h2
  · rw [kb_congr hk]; exact hr.kmask k m hm' j hj
  · rw [hm]; exact hr.buf i hi
  · rw [hm]; exact hr.out a ha
  · rw [hm]; exact hr.regions

theorem merge_lane {c : Ctx} {A : Abs} {s : State} {d k : Nat} {r z : Nat → E} {rv : Nat}
    (hr : Rep c A s) (hd : d < 32) (hm : mergeL A d k r = some z)
    (hrv : ∀ j, j < 8 → elem rv 64 j = ((r j).eval c.env).toNat) :
    ∀ j, j < 8 → elem (ExecEVEX.merge s 64 512 d k false rv) 64 j = ((z j).eval c.env).toNat := by
  intro j hj
  unfold mergeL at hm
  split at hm
  · rename_i hk; cases hm; simp only [ExecEVEX.merge, hk, if_true]; exact hrv j hj
  · rename_i hk
    split at hm
    · rename_i m hK
      cases hm
      simp only [ExecEVEX.merge, hk, if_false, show 512 / 64 = 8 from rfl]
      rw [elem64_ofElems64 _ hj, hr.kmask k m hK j hj]
      by_cases hb : bit m j = true
      · simp only [hb, if_true, Bool.false_eq_true]; rw [Nat.mod_eq_of_lt (elem_lt _ _ _)]; exact hrv j hj
      · simp only [hb, if_false, Bool.false_eq_true, ExecEVEX.getZ]
        rw [Nat.mod_eq_of_lt (elem_lt _ _ _)]; exact hr.zmm d j hd hj
    · cases hm

theorem Rep.done {c : Ctx} {A : Abs} {s : State} {d k : Nat} {r z : Nat → E} {rv : Nat} (next : W64)
    (hr : Rep c A s) (hd : d < 32) (hm : mergeL A d k r = some z)
    (hrv : ∀ j, j < 8 → elem rv 64 j = ((r j).eval c.env).toNat) :
    Rep c { A with Z := upd A.Z d z }
      { ExecEVEX.setZ s 512 d (ExecEVEX.merge s 64 512 d k false rv) with rip := next } := by
  refine hr.vecUpd d z rfl rfl rfl (fun j hj => ?_) (fun r hrd => ?_)
  · show elem ((ExecEVEX.setZ s 512 d _).zmm d) 64 j = _
    rw [lane_setZ _ _ _ _ _ hj, if_pos rfl]; exact merge_lane hr hd hm hrv j hj
  · show (ExecEVEX.setZ s 512 d _).zmm r = _
    rw [zmm_setZ, if_neg hrd]

theorem eaNat_maddr (s : State) (next : W64) (r disp : Nat) :
    eaNat s next (maddr r disp) = ((s.regs r).toNat + disp) % 2 ^ 64 := by
  have h0 : (0 : BitVec 64).toNat = 0 := rfl
  simp only [eaNat, ea, eaOff, maddr, Bool.false_eq_true, if_false,
    BitVec.toNat_add, BitVec.toNat_ofNat, h0, Nat.add_zero]
  omega

theorem eaNat_ripaddr (s : State) (next : W64) (disp : Nat) :
    eaNat s next (ripaddr disp) = (next.toNat + disp) % 2 ^ 64 := by
  simp only [eaNat, ea, eaOff, ripaddr, Bool.false_eq_true, if_false, if_true, BitVec.toNat_ofNat,
    Nat.mod_mod]

theorem setWidth_ofNat8 (k : Nat) : (BitVec.ofNat 8 k).setWidth 64 = BitVec.ofNat 64 (k % 256 % 256) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem testBit_mod256 (b i : Nat) : (b % 256).testBit i = (decide (i < 8) && b.testBit i) := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]

theorem lo_idem (x : W) (a : Nat) :
    ((x &&& ~~~(BitVec.allOnes 8).setWidth 64) ||| BitVec.ofNat 64 (a % 256)) &&&
      ~~~(BitVec.allOnes 8).setWidth 64 = x &&& ~~~(BitVec.allOnes 8).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_ofNat, testBit_mod256, hi, decide_true]
  by_cases h8 : i < 8 <;> simp [h8]

theorem lo_bit (x : W) (b j : Nat) (hj : j < 8) :
    (((x &&& ~~~(BitVec.allOnes 8).setWidth 64) ||| BitVec.ofNat 64 (b % 256)).toNat % 2 ^ 16).testBit j
      = b.testBit j := by
  rw [Nat.testBit_mod_two_pow, BitVec.testBit_toNat]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_ofNat, testBit_mod256]
  have : j < 16 := by omega
  have : j < 64 := by omega
  simp [*]

theorem decide_div_mod (x j : Nat) : decide (x / 2 ^ j % 2 = 1) = x.testBit j := by
  rw [Nat.testBit_eq_decide_div_mod_eq]

theorem Rep.setZ {c : Ctx} {A : Abs} {s : State} {d : Nat} {z : Nat → E} (rv : Nat) (next : W64)
    (hr : Rep c A s) (hrv : ∀ j, j < 8 → elem rv 64 j = ((z j).eval c.env).toNat) :
    Rep c { A with Z := upd A.Z d z } { ExecEVEX.setZ s 512 d rv with rip := next } := by
  refine hr.vecUpd d z rfl rfl rfl (fun j hj => ?_) (fun r hrd => ?_)
  · show elem ((ExecEVEX.setZ s 512 d _).zmm d) 64 j = _
    rw [lane_setZ _ _ _ _ _ hj, if_pos rfl]; exact hrv j hj
  · show (ExecEVEX.setZ s 512 d _).zmm r = _
    rw [zmm_setZ, if_neg hrd]

theorem memWord_ok {cfg : Cfg} {c : Ctx} {A : Abs} {s : State} (hw : WF cfg c) (hr : Rep c A s)
    {p off : Nat} {e : E} (h : memWord cfg A p off = some e) :
    s.mem.accessible ((if p = 0 then c.P else c.B) + off) 8 false = true ∧
      s.mem.readLE ((if p = 0 then c.P else c.B) + off) 8 = (e.eval c.env).toNat := by
  unfold memWord at h
  split at h
  · rename_i h8
    split at h
    · rename_i hp
      cases h
      rw [if_pos hp.1]
      refine ⟨?_, ?_⟩
      · rw [hr.acc]; exact accessible_sub _ hw.acP (Or.inl rfl) (by omega) (by omega)
      · rw [show c.P + off = c.P + 8 * (off / 8) by omega]
        exact lane_eq_of_ofNat (readLE8_lt _ _) (hr.buf _ hp.2)
    · split at h
      · rename_i hp1 hp
        cases h
        rw [if_neg (by omega)]
        refine ⟨?_, ?_⟩
        · rw [hr.acc]; exact accessible_mono _ hw.acB (by omega) (by omega)
        · rw [hr.readLE_out (by have := hw.disjPB; omega), show c.B + off = c.B + 8 * (off / 8) by omega]
          exact lane_eq_of_ofNat (readLE8_lt _ _) (hw.blk _ hp.2).symm
      · cases h
  · cases h

theorem wm_regions (m : Memory) (a sz : Nat) (p : Nat → Bool) (v : Nat) :
    ∀ n, (ExecAVX.writeMasked m a sz p v n).regions = m.regions
  | 0 => rfl
  | n + 1 => by
    simp only [ExecAVX.writeMasked]; split
    · rw [regions_writeLE, wm_regions m a sz p v n]
    · exact wm_regions m a sz p v n

theorem wm_bytes (m : Memory) (a sz : Nat) (p : Nat → Bool) (v x : Nat) :
    ∀ n, (∀ j, j < n → p j = true → x < a + j * sz ∨ a + j * sz + sz ≤ x) →
      (ExecAVX.writeMasked m a sz p v n).bytes x = m.bytes x
  | 0, _ => rfl
  | n + 1, h => by
    simp only [ExecAVX.writeMasked]; split
    · rename_i hp
      rw [bytes_writeLE_outside _ (h n (by omega) hp)]
      exact wm_bytes m a sz p v x n (fun j hj => h j (by omega))
    · exact wm_bytes m a sz p v x n (fun j hj => h j (by omega))

theorem wm_readLE (m : Memory) (a : Nat) (p : Nat → Bool) (v i : Nat) :
    ∀ n, (ExecAVX.writeMasked m a 8 p v n).readLE (a + 8 * i) 8 =
      if i < n ∧ p i = true then elem v 64 i else m.readLE (a + 8 * i) 8
  | 0 => by simp [ExecAVX.writeMasked]
  | n + 1 => by
    simp only [ExecAVX.writeMasked]
    by_cases hi : i = n
    · subst i
      split
      · rename_i hp
        rw [show a + n * 8 = a + 8 * n by omega, readLE_writeLE_self, if_pos ⟨by omega, hp⟩,
          show (256 : Nat) ^ 8 = 2 ^ 64 from rfl, show 8 * 8 = 64 from rfl, Nat.mod_eq_of_lt (elem_lt _ _ _)]
      · rename_i hp
        rw [wm_readLE m a p v n n, if_neg (by omega), if_neg (by simp [hp])]
    · have : (if i < n + 1 ∧ p i = true then elem v 64 i else m.readLE (a + 8 * i) 8) =
          (if i < n ∧ p i = true then elem v 64 i else m.readLE (a + 8 * i) 8) := by
        by_cases h1 : i < n
        · simp [h1, show i < n + 1 by omega]
        · simp [h1, show ¬ i < n + 1 by omega]
      rw [this]
      split
      · rw [readLE_writeLE_of_disjoint _ _ (by omega), wm_readLE m a p v i n]
      · exact wm_readLE m a p v i n

theorem bit31 (j : Nat) (hj : j < 8) : bit 31 j = decide (j < 5) := by
  revert j; decide

theorem litOf_map {α : Type} {x : E} {f : Nat → α} {y : α} (h : (litOf x).map f = some y) :
    ∃ n, x = .lit n ∧ y = f n := by
  cases x <;> simp [litOf] at h
  exact ⟨_, rfl, h.symm⟩

theorem lit_toNat (env : Nat → W) (n : Nat) : ((E.lit n).eval env).toNat = n % 2 ^ 64 := by
  simp [E.eval]

theorem vopL_sound {env : Nat → W} {o : VOp} {fd fa fb r : Nat → E} {d a b : Nat}
    (h : vopL o fd fa fb = some r)
    (hd : ∀ j, j < 8 → elem d 64 j = ((fd j).eval env).toNat)
    (ha : ∀ j, j < 8 → elem a 64 j = ((fa j).eval env).toNat)
    (hb : ∀ j, j < 8 → elem b 64 j = ((fb j).eval env).toNat) :
    ∀ j, j < 8 → elem (ExecEVEX.evalOp o.toE 64 512 d a b) 64 j = ((r j).eval env).toNat := by
  intro j hj
  cases o with
  | perm =>
    simp only [vopL] at h
    have h1 := all8_spec h j hj
    obtain ⟨n, hn, hr⟩ := litOf_map h1
    have han := ha j hj; rw [hn, lit_toNat] at han
    simp only [VOp.toE, ExecEVEX.evalOp, show 512 / 64 = 8 from rfl]
    rw [elem64_ofElems64 _ hj, Nat.mod_eq_of_lt (elem_lt _ _ _), han, hr,
      show n % 2 ^ 64 % 8 = n % 8 by omega]
    exact hb _ (Nat.mod_lt _ (by decide))
  | permt2 =>
    simp only [vopL] at h
    have h1 := all8_spec h j hj
    obtain ⟨n, hn, hr⟩ := litOf_map h1
    have han := ha j hj; rw [hn, lit_toNat] at han
    simp only [VOp.toE, ExecEVEX.evalOp, show 512 / 64 = 8 from rfl]
    rw [elem64_ofElems64 _ hj, han, hr, show n % 2 ^ 64 % (2 * 8) = n % 16 by omega]
    split
    · rw [Nat.mod_eq_of_lt (elem_lt _ _ _)]; exact hd _ (by omega)
    · rw [Nat.mod_eq_of_lt (elem_lt _ _ _)]; exact hb _ (by omega)
  | ternlog imm =>
    simp only [vopL] at h
    have h1 := all8_spec h j hj
    simp only [VOp.toE, ExecEVEX.evalOp]
    exact tern_lane h1 hj (hd j hj) (ha j hj) (hb j hj)
  | rotv =>
    simp only [vopL] at h
    have h1 := all8_spec h j hj
    obtain ⟨n, hn, hr⟩ := litOf_map h1
    have hbn := hb j hj; rw [hn, lit_toNat] at hbn
    simp only [VOp.toE, ExecEVEX.evalOp, show 512 / 64 = 8 from rfl, if_true]
    rw [elem64_ofElems64 _ hj, hbn, hr, show n % 2 ^ 64 % 64 = n % 64 by omega,
      rotl_eq _ _ (elem_lt _ _ _) (Nat.mod_lt _ (by decide)), ha j hj, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Nat.mod_eq_of_lt (BitVec.isLt _)]
    rfl
  | xor =>
    simp only [vopL, Option.some.injEq] at h
    subst h
    simp only [VOp.toE, ExecEVEX.evalOp]
    rw [elem_xor, ha j hj, hb j hj]
    simp [E.eval, BitVec.toNat_xor]
  | shuf128 imm =>
    simp only [vopL, Option.some.injEq] at h
    subst h
    simp only [VOp.toE]
    rw [show ExecEVEX.evalOp (.shuf128 imm) 64 512 d a b = ExecEVEX.evalOp (.shuf128 imm) 64 512 0 a b
      from rfl, lane_shuf128 _ _ _ _ hj]
    have h4 : imm / 4 ^ (j / 2) % 4 * 2 + j % 2 < 8 := by omega
    by_cases hc : j / 2 < 2 <;> simp only [hc, if_true, if_false]
    · exact ha _ h4
    · exact hb _ h4

theorem ro_lane {cfg : Cfg} {c : Ctx} {A : Abs} {s : State} (hw : WF cfg c) (hr : Rep c A s)
    {a : Nat} {z : Nat → E} (h : roLanes a = some z) :
    a % 64 = 0 ∧ s.mem.accessible a 64 false = true ∧
      ∀ j, j < 8 → elem (s.mem.readLE a 64) 64 j = ((z j).eval c.env).toNat := by
  unfold roLanes at h
  split at h
  · rename_i hc
    cases h
    obtain ⟨h1, h2, h3⟩ := hc
    have hro : rodataBase = 0x2001c0 := rfl
    have hrl : rodataLen = 1792 := rfl
    refine ⟨h3, ?_, fun j hj => ?_⟩
    · rw [hr.acc]; exact accessible_mono _ hw.acRo (by omega) (by omega)
    · rw [elem_readLE64 _ _ _ hj, hr.readLE_out (by have := hw.disjPRo; omega),
        show a + 8 * j = rodataBase + (a - rodataBase + 8 * j) by omega,
        roLE_eq hw.roOk 8 _ (by omega), lit_toNat, roWord]
      have := roLE_eq hw.roOk 8 (a - rodataBase + 8 * j) (by omega)
      have := readLE8_lt c.m0 (rodataBase + (a - rodataBase + 8 * j))
      omega
  · cases h

theorem bit_iff (imm i : Nat) : bit imm i = true ↔ imm / 2 ^ i % 2 = 1 := by simp [bit]

theorem blend_lane (a b imm l j : Nat) (hl : l = 128 ∨ l = 256)
    (hu : ∀ q, q < 4 → bit imm (2 * q) = bit imm (2 * q + 1)) (hj : j < l / 64) :
    elem (ExecAVX.pimmV .blendps l a b imm) 64 j =
      if bit imm (2 * j) = true then elem b 64 j else elem a 64 j := by
  rcases hl with rfl | rfl
  · simp only [ExecAVX.pimmV, ExecAVX.perLane, if_true, ExecAVX.laneImm]
    have hj2 : j < 2 := by omega
    rw [blend128 a b imm j hj2 (by rw [← bit_iff, ← bit_iff, hu j (by omega)])]
    by_cases h : bit imm (2 * j) = true
    · rw [if_pos ((bit_iff _ _).1 h), if_pos h]
    · rw [if_neg (fun x => h ((bit_iff _ _).2 x)), if_neg h]
  · simp only [ExecAVX.pimmV, ExecAVX.perLane, show (256:Nat) ≠ 128 by decide, if_false,
      show 256 / 128 = 2 from rfl]
    rw [elem64_ofElems128 2 _ (by omega)]
    have hq : j % 2 < 2 := by omega
    have key : ∀ i, ExecAVX.laneImm .blendps (j / 2) imm / 2 ^ i % 2 = imm / 2 ^ (4 * (j / 2) + i) % 2 := by
      intro i
      simp only [ExecAVX.laneImm]
      split
      · rename_i h0; rw [h0]; simp
      · have h1 : j / 2 = 1 := by omega
        rw [h1, Nat.div_div_eq_div_mul, show 4 * 1 + i = 4 + i by omega, Nat.pow_add]
    rw [blend128 _ _ _ _ hq (by
      rw [key, key, show 4 * (j / 2) + 2 * (j % 2) = 2 * j by omega,
        show 4 * (j / 2) + (2 * (j % 2) + 1) = 2 * j + 1 by omega, ← bit_iff, ← bit_iff, hu j (by omega)])]
    rw [key, show 4 * (j / 2) + 2 * (j % 2) = 2 * j by omega, elem64_of128 _ _ _ hq, elem64_of128 _ _ _ hq,
      show 2 * (j / 2) + j % 2 = j by omega]
    by_cases h : bit imm (2 * j) = true
    · rw [if_pos ((bit_iff _ _).1 h), if_pos h]
    · rw [if_neg (fun x => h ((bit_iff _ _).2 x)), if_neg h]

theorem aexec_sound {cfg : Cfg} {c : Ctx} {A A' : Abs} {s : State} {op : Op} {nx len : Nat}
    (hw : WF cfg c) (hr : Rep c A s) (h : aexec cfg A nx op = some A')
    (hnx : (s.rip.toNat + len) % 2 ^ 64 = base + nx) :
    ∃ s', exec op.toInstr len s = .ok s' ∧ Rep c A' s' ∧
      s'.rip = BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) := by
  cases op with
  | movRR d r =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      cases h
      simp only [Op.toInstr, exec, readSrc, readLoc, writeLoc, State.getReg, State.putReg,
        BitVec.setWidth_eq, true_or, ite_true]
      refine ⟨_, rfl, ?_, rfl⟩
      refine hr.gpr d (A.R r) hc.2.2.1 ?_ (fun _ => rfl) rfl rfl
      simp only [State.setRip, State.setReg, hr.reg r hc.2.1 hc.2.2.2]
    · cases h
  | movRI d k =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      cases h
      simp only [Op.toInstr, exec, readSrc, writeLoc, State.putReg, BitVec.setWidth_eq, true_or,
        ite_true]
      refine ⟨_, rfl, ?_, rfl⟩
      refine hr.gpr d _ hc.2 ?_ (fun _ => rfl) rfl rfl
      funext i; simp only [State.setRip, State.setReg, G.eval]
      split
      · apply BitVec.eq_of_toNat_eq; simp
      · rfl
    · cases h
  | movR8 d k =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      have hreg := hr.reg d (by omega) (by omega)
      simp only [Op.toInstr, exec, readSrc, writeLoc, State.putReg, show ¬ ((8:Nat) = 64 ∨ (8:Nat) = 32) by decide,
        if_false, setWidth_ofNat8]
      split at h
      · rename_i n hv
        cases h
        refine ⟨_, rfl, ?_, rfl⟩
        refine hr.gpr d _ (by omega) ?_ (fun _ => rfl) rfl rfl
        funext i; simp only [State.setRip, State.setReg, G.eval]
        split
        · subst i; rw [hreg, hv]; simp only [G.eval, Nat.mod_mod]
        · rfl
      · rename_i n b hv
        cases h
        refine ⟨_, rfl, ?_, rfl⟩
        refine hr.gpr d _ (by omega) ?_ (fun _ => rfl) rfl rfl
        funext i; simp only [State.setRip, State.setReg, G.eval]
        split
        · subst i; rw [hreg, hv]; simp only [G.eval, lo_idem, Nat.mod_mod]
        · rfl
      · cases h
    · cases h
  | nop =>
    simp only [aexec, Option.some.injEq] at h
    subst h
    simp only [Op.toInstr, exec]
    refine ⟨_, rfl, ?_, rfl⟩
    exact ⟨hr.reg, hr.rsp, hr.zmm, hr.kmask, hr.buf, hr.out, hr.regions⟩
  | lea d r disp =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      split at h
      · rename_i p off hR
        cases h
        have hreg := hr.reg r hc.2.2.1 hc.2.2.2.1
        rw [hR] at hreg
        simp only [Op.toInstr, exec, State.putReg, true_or, ite_true, BitVec.setWidth_eq]
        refine ⟨_, rfl, ?_, rfl⟩
        refine hr.gpr d _ hc.2.1 ?_ (fun _ => rfl) rfl rfl
        funext i; simp only [State.setRip, State.setReg]
        split
        · subst i
          apply BitVec.eq_of_toNat_eq
          have h0 : (0 : BitVec 64).toNat = 0 := rfl
          simp only [ea, eaOff, maddr, Bool.false_eq_true, if_false, hreg, G.eval,
            BitVec.toNat_add, BitVec.toNat_ofNat, h0]
          omega
        · rfl
      · cases h
    · cases h
  | kmov k r =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      split at h
      · rename_i n b hR
        cases h
        have hreg := hr.reg r hc.2.1 hc.2.2
        rw [hR] at hreg
        simp only [Op.toInstr, exec, ExecEVEX.exec, ExecEVEX.rdK]
        refine ⟨_, rfl, ?_, rfl⟩
        refine ⟨hr.reg, hr.rsp, hr.zmm, fun k' m hm j hj => ?_, hr.buf, hr.out, hr.regions⟩
        simp only [upd] at hm
        split at hm
        · subst k'
          cases hm
          simp only [ExecEVEX.kb, ExecEVEX.setK, if_true, BitVec.toNat_ofNat,
            bit, decide_div_mod, hreg, G.eval]
          rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide : 2 ^ 16 ≤ 2 ^ 64)),
            lo_bit _ _ _ hj]
        · rename_i hne
          have := hr.kmask k' m hm j hj
          simp only [ExecEVEX.kb, ExecEVEX.setK, if_neg hne] at this ⊢
          exact this
      · cases h
    · cases h
  | zload d r disp k =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      obtain ⟨hd, hr16, hr4, hk0, hk8, hdisp⟩ := hc
      split at h
      · rename_i p off m hR hK
        generalize hL : (if p = 0 then 224 else 184) = L at h
        split at h
        · rename_i hb
          subst hL
          obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
          have hreg := hr.reg r hr16 hr4
          rw [hR] at hreg
          have hspec := all8_spec hz
          have hbase : (if p = 0 then c.P else c.B) + off + disp + 64 ≤ 2 ^ 47 := by
            have := hw.bP; have := hw.bB
            split <;> split at hb <;> omega
          have haddr : ((s.regs r).toNat + disp) % 2 ^ 64 = (if p = 0 then c.P else c.B) + off + disp := by
            rw [hreg]; simp only [G.eval, BitVec.toNat_ofNat]; omega
          have hacc : ∀ i, i < 512 / 64 → (!ExecEVEX.kb s k i ||
              s.mem.accessible ((if p = 0 then c.P else c.B) + off + disp + i * (64 / 8)) (64 / 8) false) = true := by
            intro i hi
            rw [hr.kmask k m hK i hi]
            cases hbi : bit m i
            · rfl
            · have h1 := hspec i hi; rw [hbi, if_pos rfl] at h1
              have h2 := (memWord_ok hw hr h1).1
              rw [show (if p = 0 then c.P else c.B) + off + disp + i * (64 / 8) =
                (if p = 0 then c.P else c.B) + (off + disp + 8 * i) by omega]
              simp [h2]
          simp only [Op.toInstr, exec, ExecEVEX.exec, ExecEVEX.rdV, ExecEVEX.rdMasked, eaNat_maddr, haddr,
            Bool.false_eq_true, false_and, if_false, ne_eq, not_true_eq_false, hk0, not_false_eq_true,
            and_self, if_true, allN_of hacc, Bool.not_true, gt_iff_lt,
            show ¬ (2 ^ 47 < (if p = 0 then c.P else c.B) + off + disp + 512 / 8) by omega]
          refine ⟨_, rfl, ?_, rfl⟩
          refine hr.setZ _ _ fun j hj => ?_
          simp only [ExecEVEX.merge, hk0, if_false, show 512 / 64 = 8 from rfl]
          rw [elem64_ofElems64 _ hj, hr.kmask k m hK j hj]
          have h1 := hspec j hj
          cases hbj : bit m j
          · rw [hbj] at h1
            simp only [Bool.false_eq_true, if_false, Option.some.injEq] at h1
            rw [← h1]; rfl
          · rw [hbj, if_pos rfl] at h1
            simp only [if_true]
            rw [elem64_ofElems64 _ hj, ExecEVEX.kb, ← ExecEVEX.kb, hr.kmask k m hK j hj, hbj, if_pos rfl,
              show 512 / 8 = 64 from rfl, elem_readLE64 _ _ _ hj, Nat.mod_mod,
              Nat.mod_eq_of_lt (readLE8_lt _ _), ← (memWord_ok hw hr h1).2]
            congr 1; omega
        · cases h
      · cases h
    · cases h
  | zstore r disp sr k =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      obtain ⟨hs, hr16, hr4, hk0, hk8, hdisp⟩ := hc
      subst hdisp
      split at h
      · rename_i off m hR hK
        split at h
        · rename_i hb
          obtain ⟨h8, h25, hm31⟩ := hb
          subst hm31
          cases h
          have hreg := hr.reg r hr16 hr4
          rw [hR] at hreg
          have hP := hw.bP
          have haddr : ((s.regs r).toNat + 0) % 2 ^ 64 = c.P + off := by
            rw [hreg]; simp only [G.eval, if_true, BitVec.toNat_ofNat]; omega
          have hkb : ∀ i, i < 8 → ExecEVEX.kb s k i = decide (i < 5) := fun i hi => by
            rw [hr.kmask k 31 hK i hi, bit31 i hi]
          have hacc : ∀ w, ∀ i, i < 512 / 64 → (!ExecEVEX.kb s k i ||
              s.mem.accessible (c.P + off + i * (64 / 8)) (64 / 8) w) = true := by
            intro w i hi
            rw [hkb i hi]
            by_cases h5 : i < 5
            · rw [hr.acc]
              have := accessible_sub _ hw.acP (w := w) (Or.inr rfl) (a := c.P + off + i * (64 / 8)) (n := 64 / 8)
                (by omega) (by omega)
              simp [this]
            · simp [h5]
          simp only [Op.toInstr, exec, ExecEVEX.exec, ExecEVEX.stMasked, eaNat_maddr, haddr,
            Bool.false_eq_true, false_and, if_false, hk0, allN_of (hacc false), allN_of (hacc true),
            Bool.not_true, gt_iff_lt, if_true, show ¬ (2 ^ 47 < c.P + off + 512 / 8) by omega]
          refine ⟨_, rfl, ?_, rfl⟩
          have hout : ∀ x, (x < c.P + off ∨ c.P + off + 40 ≤ x) →
              (ExecAVX.writeMasked s.mem (c.P + off) (64 / 8) (fun i => ExecEVEX.kb s k i)
                (ExecEVEX.getZ s 512 sr) (512 / 64)).bytes x = s.mem.bytes x := by
            intro x hx
            refine wm_bytes _ _ _ _ _ _ _ fun j hj hp => ?_
            rw [hkb j hj] at hp
            have : j < 5 := of_decide_eq_true hp
            omega
          refine ⟨hr.reg, hr.rsp, hr.zmm, fun k' m' hm' j hj => ?_, fun i hi => ?_, fun a ha => ?_, ?_⟩
          · exact hr.kmask k' m' hm' j hj
          · simp only
            split
            · rename_i hi'
              have := wm_readLE s.mem (c.P + off) (fun i => ExecEVEX.kb s k i) (ExecEVEX.getZ s 512 sr)
                (i - off / 8) 8
              rw [show c.P + off + 8 * (i - off / 8) = c.P + 8 * i by omega, if_pos ⟨by omega, by
                rw [hkb _ (by omega)]; exact decide_eq_true (by omega)⟩] at this
              show BitVec.ofNat 64 ((ExecAVX.writeMasked s.mem (c.P + off) 8 (fun i => ExecEVEX.kb s k i)
                (ExecEVEX.getZ s 512 sr) 8).readLE (c.P + 8 * i) 8) = _
              rw [this, ExecEVEX.getZ, if_pos rfl, hr.zmm sr _ hs (by omega)]
              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
            · rename_i hi'
              rw [← hr.buf i hi]
              exact congrArg (BitVec.ofNat 64) (readLE_congr fun t ht => hout _ (by omega))
          · rw [← hr.out a ha]
            exact hout a (by omega)
          · show (ExecAVX.writeMasked _ _ _ _ _ _).regions = _
            rw [wm_regions]; exact hr.regions
        · cases h
      · cases h
    · cases h
  | zloadRip d disp =>
    simp only [aexec] at h
    split at h
    · rename_i hd
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
      have hnext : (BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)).toNat = base + nx := by
        rw [BitVec.toNat_ofNat, Nat.mod_mod, hnx]
      obtain ⟨h64, hacc, hl⟩ := ro_lane hw hr hz
      simp only [Op.toInstr, exec, ExecEVEX.exec, ExecEVEX.rdV, eaNat_ripaddr, hnext, h64,
        ne_eq, not_true_eq_false, and_false, if_false, true_and, show 512 / 8 = 64 from rfl, load,
        hacc, if_true, ExecEVEX.done, Nat.reduceDiv]
      refine ⟨_, rfl, ?_, rfl⟩
      exact hr.done _ hd (by simp [mergeL]) hl
    · cases h
  | zmov d sr k =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
      simp only [Op.toInstr, exec, ExecEVEX.exec, ExecEVEX.done]
      refine ⟨_, rfl, ?_, rfl⟩
      exact hr.done _ hc.1 hz fun j hj => by simp only [ExecEVEX.getZ, if_true]; exact hr.zmm sr j hc.2.1 hj
    · cases h
  | vop o d s1 s2 k =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      split at h
      · rename_i r hv
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
        have hcount : ExecEVEX.EOp.count o.toE = false := by cases o <;> rfl
        simp only [Op.toInstr, exec, ExecEVEX.exec, ExecEVEX.rdV, hcount, Bool.false_eq_true, if_false,
          ExecEVEX.done]
        refine ⟨_, rfl, ?_, rfl⟩
        refine hr.done _ hc.1 hz (vopL_sound hv ?_ ?_ ?_) <;> intro j hj <;>
          simp only [ExecEVEX.getZ, if_true] <;> apply hr.zmm _ j _ hj <;> omega
      · cases h
    · cases h
  | rotvRip d s1 disp =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      split at h
      · rename_i b hb
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
        have hnext : (BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)).toNat = base + nx := by
          rw [BitVec.toNat_ofNat, Nat.mod_mod, hnx]
        obtain ⟨h64, hacc, hl⟩ := ro_lane hw hr hb
        simp only [Op.toInstr, exec, ExecEVEX.exec, ExecEVEX.rdV, eaNat_ripaddr, hnext,
          ne_eq, not_true_eq_false, and_false, if_false, show 512 / 8 = 64 from rfl, load,
          hacc, if_true, ExecEVEX.done, ExecEVEX.EOp.count, Bool.false_eq_true, Nat.reduceDiv]
        refine ⟨_, rfl, ?_, rfl⟩
        refine hr.done _ hc.1 (r := z) (by simp [mergeL]) ?_
        refine vopL_sound (o := .rotv) hz (fun j hj => ?_) (fun j hj => ?_) hl
        · simp only [ExecEVEX.getZ, if_true]; exact hr.zmm _ j hc.1 hj
        · simp only [ExecEVEX.getZ, if_true]; exact hr.zmm _ j hc.2 hj
      · cases h
    · cases h
  | rot d sr imm =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      cases h
      simp only [Op.toInstr, exec, ExecEVEX.exec, ExecEVEX.rdV, ExecEVEX.done]
      refine ⟨_, rfl, ?_, rfl⟩
      refine hr.done _ hc.1 (r := fun j => .rol (A.Z sr j) (imm % 64)) (by simp [mergeL]) fun j hj => ?_
      simp only [ExecEVEX.evalUop, show 512 / 64 = 8 from rfl, if_true, ExecEVEX.getZ]
      rw [elem64_ofElems64 _ hj, rotl_eq _ _ (elem_lt _ _ _) (Nat.mod_lt _ (by decide)),
        hr.zmm sr j hc.2 hj, BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.mod_eq_of_lt (BitVec.isLt _)]
      rfl
    · cases h
  | ins e cc d s1 s2 imm =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      obtain ⟨hd, h1, h2, hcc⟩ := hc
      cases h
      simp only [Op.toInstr, exec, ExecEVEX.exec, ExecEVEX.rdLow, ExecEVEX.done, ExecEVEX.merge, if_true]
      refine ⟨_, rfl, ?_, rfl⟩
      refine hr.setZ _ _ fun j hj => ?_
      simp only [ExecEVEX.getZ, if_true]
      rcases hcc with rfl | rfl
      · rw [show 512 / 128 = 4 from rfl, elem64_ofElems128 4 _ (by omega)]
        simp only [Nat.reduceDiv]
        by_cases hq : j / 2 = imm % 4
        · rw [if_pos hq, if_pos hq, lane_modl _ 128 _ (Or.inl rfl), if_pos (by omega)]
          exact hr.zmm s2 _ h2 (by omega)
        · rw [if_neg hq, if_neg hq, elem64_of128 _ _ _ (by omega), show 2 * (j / 2) + j % 2 = j by omega]
          exact hr.zmm s1 j h1 hj
      · rw [show 512 / 256 = 2 from rfl, elem64_ofElems256 2 _ (by omega)]
        simp only [Nat.reduceDiv]
        by_cases hq : j / 4 = imm % 2
        · rw [if_pos hq, if_pos hq, lane_modl _ 256 _ (Or.inr rfl), if_pos (by omega)]
          exact hr.zmm s2 _ h2 (by omega)
        · rw [if_neg hq, if_neg hq, elem64_of256 _ _ _ (by omega), show 4 * (j / 4) + j % 4 = j by omega]
          exact hr.zmm s1 j h1 hj
    · cases h
  | blend l d s1 s2 imm =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      obtain ⟨hd, h1, h2, hl, himm, hall⟩ := hc
      cases h
      have hu : ∀ q, q < 4 → bit imm (2 * q) = bit imm (2 * q + 1) := by
        intro q hq
        have := List.all_eq_true.1 hall q (List.mem_range.2 hq)
        simpa using this
      have hrd : ∀ ea', ExecAVX.rd s ea' (l / 8) (.xmm s2) = .ok (ExecAVX.getV s l s2) := by
        intro ea'; rcases hl with rfl | rfl <;> rfl
      simp only [Op.toInstr, exec, ExecAVX.exec, hrd, ExecAVX.doneV]
      refine ⟨_, rfl, ?_, rfl⟩
      refine hr.vecUpd d _ rfl rfl rfl (fun j hj => ?_) (fun r hrd => ?_)
      · show elem ((ExecAVX.setV s l d _).zmm d) 64 j = _
        rw [zmm_setVA _ _ _ _ _ hl, if_pos rfl, lane_modl _ _ _ hl]
        by_cases hjl : j < l / 64
        · rw [if_pos hjl, if_pos hjl, blend_lane _ _ _ _ _ hl hu hjl]
          have getV_lane : ∀ n, elem (ExecAVX.getV s l n) 64 j = elem (s.zmm n) 64 j := by
            intro n; rcases hl with rfl | rfl
            · simp only [ExecAVX.getV, show (128:Nat) ≠ 256 by decide, if_false, xmm_eq]
              rw [lane_modl _ 128 _ (Or.inl rfl), if_pos hjl]
            · simp only [ExecAVX.getV, if_true, ymm_eq]
              rw [lane_modl _ 256 _ (Or.inr rfl), if_pos hjl]
          rw [getV_lane, getV_lane]
          by_cases hb : bit imm (2 * j) = true
          · rw [if_pos hb, if_pos hb]; exact hr.zmm _ _ (by omega) hj
          · rw [if_neg hb, if_neg hb]; exact hr.zmm _ _ (by omega) hj
        · rw [if_neg hjl, if_neg hjl, lit_toNat]
      · show (ExecAVX.setV s l d _).zmm r = _
        rw [zmm_setVA _ _ _ _ _ hl, if_neg hrd]
    · cases h
  | movq d r disp =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      obtain ⟨hd, h16, h4, hon⟩ := hc
      have hreg := hr.reg r h16 h4
      have key : ∀ (n rv : Nat), A.R r = .v n → RcOk c (((c.env n).toNat + disp) % 2 ^ 64) (c.env rv) →
          ∃ s', exec (Op.movq d r disp).toInstr len s = .ok s' ∧
            Rep c { A with Z := upd A.Z d fun j => if j = 0 then .var rv else .lit 0 } s' ∧
            s'.rip = BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) := by
        intro n rv hR hok
        obtain ⟨hacc, hdis, hwv⟩ := hok
        rw [hR] at hreg
        have haddr : (ea s (BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)) (maddr r disp)).toNat =
            ((c.env n).toNat + disp) % 2 ^ 64 := by
          have := eaNat_maddr s (BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)) r disp
          simp only [eaNat] at this; rw [this, hreg]; rfl
        simp only [Op.toInstr, exec, ExecAVX.exec, ExecAVX.rd, haddr, load, hr.acc, hacc, if_true,
          ExecAVX.doneV]
        refine ⟨_, rfl, ?_, rfl⟩
        refine hr.vecUpd d _ rfl rfl rfl (fun j hj => ?_) (fun r' hrd => ?_)
        · show elem ((ExecAVX.setV s 128 d _).zmm d) 64 j = _
          rw [zmm_setVA _ _ _ _ _ (Or.inl rfl), if_pos rfl, lane_modl _ _ _ (Or.inl rfl),
            hr.readLE_out hdis]
          have hlt := readLE8_lt c.m0 (((c.env n).toNat + disp) % 2 ^ 64)
          by_cases h0 : j = 0
          · subst h0
            rw [if_pos (by decide), if_pos rfl]
            simp only [E.eval]
            rw [hwv, toNat_ofNat_readLE]
            simp only [elem, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
            exact Nat.mod_eq_of_lt hlt
          · rw [if_neg h0, lit_toNat]
            by_cases h1 : j = 1
            · subst h1
              rw [if_pos (by decide)]
              simp only [elem, Nat.mul_one]
              rw [Nat.div_eq_of_lt hlt]
            · rw [if_neg (by omega)]
        · show (ExecAVX.setV s 128 d _).zmm r' = _
          rw [zmm_setVA _ _ _ _ _ (Or.inl rfl), if_neg hrd]
      split at h
      · rename_i n hR
        split at h
        · rename_i hc0
          cases h
          obtain ⟨hn, hd0⟩ := hc0
          subst hn hd0
          exact key _ _ hR (hw.rc0 hon)
        · split at h
          · rename_i _ hc1
            cases h
            obtain ⟨hn, hd1⟩ := hc1
            subst hn hd1
            exact key _ _ hR (hw.rc1 hon)
          · cases h
      · cases h
    · cases h
  | pxor d s1 s2 =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      obtain ⟨hd, h1, h2⟩ := hc
      cases h
      simp only [Op.toInstr, exec, readV, State.getV, show (128:Nat) ≠ 256 by decide, if_false, vecBin,
        State.setRip]
      refine ⟨_, rfl, ?_, rfl⟩
      refine hr.vecUpd d _ rfl rfl rfl (fun j hj => ?_) (fun r hrd => ?_)
      · show elem ((s.setV 128 d _).zmm d) 64 j = _
        rw [zmm_setVS _ _ _ _ _ (Or.inl rfl), if_pos rfl, lane_modl _ _ _ (Or.inl rfl)]
        by_cases hj2 : j < 2
        · rw [if_pos (by omega), if_pos hj2, elem_xor, xmm_eq, xmm_eq, lane_modl _ _ _ (Or.inl rfl),
            lane_modl _ _ _ (Or.inl rfl), if_pos (by omega), if_pos (by omega), hr.zmm s1 j (by omega) hj,
            hr.zmm s2 j (by omega) hj]
          simp [E.eval, BitVec.toNat_xor]
        · rw [if_neg (by omega), if_neg hj2, lit_toNat]
      · show (s.setV 128 d _).zmm r = _
        rw [zmm_setVS _ _ _ _ _ (Or.inl rfl), if_neg hrd]
    · cases h
  | vzu =>
    simp only [aexec, Option.some.injEq] at h
    subst h
    simp only [Op.toInstr, exec, State.setRip]
    refine ⟨_, rfl, ?_, rfl⟩
    refine hr.vec _ rfl rfl rfl fun r j hr32 hj => ?_
    show elem (State.zmm ({ s with ymmHi := fun i => if i < 16 then 0 else s.ymmHi i, zmmHi := fun i => if i < 16 then 0 else s.zmmHi i } : State) r) 64 j = _
    rw [zmm_vzu]
    by_cases h16 : r < 16
    · rw [if_pos h16, lane_modl _ _ _ (Or.inl rfl)]
      by_cases hj2 : 2 ≤ j
      · rw [if_neg (by omega), if_pos ⟨h16, hj2⟩, lit_toNat]
      · rw [if_pos (by omega), if_neg (by omega)]; exact hr.zmm r j hr32 hj
    · rw [if_neg h16, if_neg (by omega)]; exact hr.zmm r j hr32 hj


/-! ## Code fetching and runs -/

set_option maxRecDepth 20000 in
theorem code_length : code.length = codeLen := by rfl

theorem fetch_at (ret pc : Nat) (h : pc < codeLen) :
    (program.withExit ret).fetch (base + pc) = some (window pc) := by
  rw [Program.fetch_withExit, Program.fetch_eq]
  simp only [program]
  rw [Program.fetchIn_cons_hit (by simp) (by simp only [code_length]; omega)]
  simp [window]

theorem stubAt_none (ret pc : Nat) : (program.withExit ret).stubAt pc = none := by
  rw [Program.stubAt_withExit, Program.stubAt_eq]; rfl

theorem rip_toNat {pc : Nat} (h : pc < codeLen) : (BitVec.ofNat 64 (base + pc)).toNat = base + pc := by
  simp only [BitVec.toNat_ofNat]; unfold base codeLen at *; omega

/-- A return address outside the function's code. -/
def OutCode (ret : Nat) : Prop := ret < base ∨ base + codeLen ≤ ret

theorem runA_sound {cfg : Cfg} {c : Ctx} {stop ret : Nat} (hw : WF cfg c) (hret : OutCode ret) :
    ∀ fuel pc A A' s, runA cfg stop fuel pc A = some A' → Rep c A s →
      s.rip = BitVec.ofNat 64 (base + pc) →
      ∃ k s', Program.Steps (program.withExit ret) s k s' ∧ Rep c A' s' ∧
        s'.rip = BitVec.ofNat 64 (base + stop) := by
  intro fuel
  induction fuel with
  | zero => intro pc A A' s h; simp [runA] at h
  | succ fuel ih =>
    intro pc A A' s h hr hrip
    unfold runA at h
    split at h
    · rename_i hpc
      cases h; subst hpc
      exact ⟨0, s, .refl s, hr, hrip⟩
    · split at h
      · rename_i hlt
        split at h
        · rename_i i len hdec
          split at h
          · rename_i hle
            split at h
            · rename_i op hop
              split at h
              · rename_i heq
                split at h
                · rename_i A1 hA1
                  subst heq
                  have hnx : (s.rip.toNat + len) % 2 ^ 64 = base + (pc + len) := by
                    rw [hrip, rip_toNat hlt]; unfold base codeLen at *; omega
                  obtain ⟨s1, hex, hr1, hrip1⟩ := aexec_sound hw hr hA1 hnx
                  have hst : Janus.Amd64.step (window pc) s = .ok s1 := by
                    rw [step_of_decode hdec]; exact hex
                  have hrip1' : s1.rip = BitVec.ofNat 64 (base + (pc + len)) := by
                    rw [hrip1, hnx]
                  obtain ⟨k, s', hs, hr', hrip'⟩ := ih (pc + len) A1 A' s1 h hr1 hrip1'
                  refine ⟨k + 1, s', .step ?_ (stubAt_none ret _) ?_ hst hs, hr', hrip'⟩
                  · rw [hrip, rip_toNat hlt, Program.exitAddr_withExit]; unfold OutCode at hret; omega
                  · rw [hrip, rip_toNat hlt]; exact fetch_at ret pc hlt
                · cases h
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h

end KeccakAvx
