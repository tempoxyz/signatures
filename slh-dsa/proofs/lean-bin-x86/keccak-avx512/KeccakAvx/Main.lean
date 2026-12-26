/-
The end-to-end theorem: absorb, run from its entry on the Janus x86-64 semantics, returns to
its caller with the state buffer holding the specification's absorb of the input blocks.

Each straight-line segment is an abstract run (Segments.lean) whose check holds by decide
+kernel (Checks.lean); runA_sound turns it into real Program.Steps. The scalar code in between
(Scalar.lean, Loop.lean) is stepped directly. Invariants at the loop heads (offsets 352 and
432) and induction over rounds and blocks compose the pieces.
-/
import KeccakAvx.Checks
import KeccakAvx.Loop

namespace KeccakAvx
open Janus.Amd64
open Janus.Arm64 (elem ofElems)
open Janus.Arm64.Memory

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## The specification of absorb -/

/-- Word i (little-endian) of block t of the input at I. -/
def blockW (m : Memory) (I t i : Nat) : W := BitVec.ofNat 64 (m.readLE (I + 136 * t + 8 * i) 8)

/-- XOR a 17-word block into the first 17 lanes. -/
def xorBlock (a : Spec.Keccak.State) (w : Nat → W) : Spec.Keccak.State :=
  Array.ofFn (n := 25) fun i => if i.val < 17 then a[i.val]! ^^^ w i.val else a[i.val]!

/-- The state after absorbing the first t blocks of the input at I (rate 136, Keccak-f[1600]). -/
def absorbN (m : Memory) (I : Nat) (a : Spec.Keccak.State) : Nat → Spec.Keccak.State
  | 0 => a
  | t + 1 => Spec.Keccak.permute (xorBlock (absorbN m I a t) (blockW m I t))

/-- The 25 little-endian lanes of the buffer at P. -/
def lanesAt (m : Memory) (P : Nat) : Spec.Keccak.State :=
  Array.ofFn (n := 25) fun i => BitVec.ofNat 64 (m.readLE (P + 8 * i.val) 8)

theorem lanesAt_size (m : Memory) (P : Nat) : (lanesAt m P).size = 25 := by simp [lanesAt]

theorem lanesAt_get (m : Memory) (P : Nat) {i : Nat} (hi : i < 25) :
    (lanesAt m P)[i]! = BitVec.ofNat 64 (m.readLE (P + 8 * i) 8) := by
  rw [getElem!_pos _ _ (by rw [lanesAt_size]; exact hi)]
  simp [lanesAt]

theorem xorBlock_size (a : Spec.Keccak.State) (w : Nat → W) : (xorBlock a w).size = 25 := by
  simp [xorBlock]

theorem xorBlock_get (a : Spec.Keccak.State) (w : Nat → W) {i : Nat} (hi : i < 25) :
    (xorBlock a w)[i]! = if i < 17 then a[i]! ^^^ w i else a[i]! := by
  rw [getElem!_pos _ _ (by rw [xorBlock_size]; exact hi)]
  simp [xorBlock]

/-! ## Rounds -/

/-- The state after the first k rounds. -/
def iter (k : Nat) (a : Spec.Keccak.State) : Spec.Keccak.State :=
  (Spec.Keccak.rc.toList.take k).foldl Spec.Keccak.round a

theorem round_size (a : Spec.Keccak.State) (c : W) : (Spec.Keccak.round a c).size = 25 := by
  rw [round_eq]; simp

theorem foldl_round_size (l : List W) : ∀ (a : Spec.Keccak.State), a.size = 25 →
    (l.foldl Spec.Keccak.round a).size = 25 := by
  induction l with
  | nil => intro a h; exact h
  | cons c l ih => intro a _; rw [List.foldl_cons]; exact ih _ (round_size a c)

theorem iter_size {a : Spec.Keccak.State} (h : a.size = 25) (k : Nat) : (iter k a).size = 25 :=
  foldl_round_size _ _ h

theorem rc_len : Spec.Keccak.rc.toList.length = 24 := by rfl

theorem iter_succ (a : Spec.Keccak.State) {k : Nat} (hk : k < 24) :
    iter (k + 1) a = Spec.Keccak.round (iter k a) Spec.Keccak.rc[k]! := by
  unfold iter
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem (by rw [rc_len]; exact hk)]
  simp only [Option.toList_some, List.foldl_cons, List.foldl_nil, Array.getElem_toList]
  rw [getElem!_pos Spec.Keccak.rc k (by rw [← Array.length_toList, rc_len]; exact hk)]

theorem iter_24 (a : Spec.Keccak.State) : iter 24 a = Spec.Keccak.permute a := by
  unfold iter Spec.Keccak.permute
  rw [List.take_of_length_le (by rw [rc_len]; exact Nat.le_refl _), Array.foldl_toList]

theorem permute_size {a : Spec.Keccak.State} (h : a.size = 25) : (Spec.Keccak.permute a).size = 25 := by
  rw [← iter_24]; exact iter_size h 24

theorem absorbN_size {m : Memory} {I : Nat} {a : Spec.Keccak.State} (h : a.size = 25) :
    ∀ t, (absorbN m I a t).size = 25
  | 0 => h
  | t + 1 => permute_size (xorBlock_size _ _)

/-! ## The round over expressions, needing only the 25 lanes -/

section
open Spec.Keccak
variable {L : Nat → E} {env : Nat → W} {a : Spec.Keccak.State}

theorem eval_parE25 (h : ∀ j, j < 25 → (L j).eval env = a[j]!) {x : Nat} (hx : x < 5) :
    (parE L x).eval env = parity a x := by
  simp only [parE, E.eval, Spec.Keccak.parity]
  rw [h x (by omega), h (x + 5) (by omega), h (x + 10) (by omega), h (x + 15) (by omega),
    h (x + 20) (by omega)]

theorem eval_thetaE25 (h : ∀ j, j < 25 → (L j).eval env = a[j]!) {i : Nat} (hi : i < 25) :
    (thetaE L i).eval env = theta a i := by
  simp only [thetaE, deltaE, E.eval, theta, delta]
  rw [h i hi, eval_parE25 h (Nat.mod_lt _ (by decide)), eval_parE25 h (Nat.mod_lt _ (by decide))]

theorem eval_rhoPiE25 (h : ∀ j, j < 25 → (L j).eval env = a[j]!) (i : Nat) :
    (rhoPiE L i).eval env = rhoPi a i := by
  simp only [rhoPiE, E.eval, rhoPi]
  rw [eval_thetaE25 h (by omega)]

theorem eval_roundE25 (h : ∀ j, j < 25 → (L j).eval env = a[j]!) {c : E} {cv : W} (hc : c.eval env = cv)
    (i : Nat) (hi : i < 25) : (roundE L c i).eval env = (round a cv)[i]! := by
  have hb : ∀ k, k < 25 → (rhoPiE L k).eval env = (Array.ofFn (n := 25) fun i => rhoPi a i.val)[k]! := by
    intro k hk
    rw [eval_rhoPiE25 h, getElem!_pos _ _ (by simpa using hk), Array.getElem_ofFn]
  have hchi : (chiE (rhoPiE L) i).eval env = chi (Array.ofFn (n := 25) fun i => rhoPi a i.val) i := by
    simp only [chiE, E.eval, chi]
    rw [hb i hi, hb _ (by omega), hb _ (by omega)]
  rw [round_eq, getElem!_pos _ _ (by simpa using hi), Array.getElem_ofFn]
  simp only [roundE]
  split
  · simp [E.eval, hchi, hc]
  · simp [hchi]

end

/-! ## The environment of a segment's abstract run -/

/-- Variable values: 700 + r is register r, 600 / 601 the round constants, 500 + i block word i,
400 + i buffer word i, 100 + 8 r + j lane j of ZMM register r. -/
def envOf (M0 : Memory) (P B : Nat) (s : State) (w0 w1 : W) (n : Nat) : W :=
  if 700 ≤ n then s.regs (n - 700)
  else if n = 600 then w0
  else if n = 601 then w1
  else if 500 ≤ n then BitVec.ofNat 64 (M0.readLE (B + 8 * (n - 500)) 8)
  else if 400 ≤ n then BitVec.ofNat 64 (s.mem.readLE (P + 8 * (n - 400)) 8)
  else BitVec.ofNat 64 (elem (s.zmm ((n - 100) / 8)) 64 ((n - 100) % 8))

def ctxOf (M0 : Memory) (P B : Nat) (s : State) (w0 w1 : W) : Ctx :=
  { P := P, B := B, m0 := M0, env := envOf M0 P B s w0 w1, sp := s.regs 4 }

section
variable {M0 : Memory} {P B : Nat} {s : State} {w0 w1 : W}

theorem envOf_reg (r : Nat) : envOf M0 P B s w0 w1 (700 + r) = s.regs r := by
  simp [envOf]

theorem envOf_600 : envOf M0 P B s w0 w1 600 = w0 := by simp [envOf]
theorem envOf_601 : envOf M0 P B s w0 w1 601 = w1 := by simp [envOf]

theorem envOf_blk {i : Nat} (hi : i < 100) :
    envOf M0 P B s w0 w1 (500 + i) = BitVec.ofNat 64 (M0.readLE (B + 8 * i) 8) := by
  have h1 : ¬ (700 ≤ 500 + i) := by omega
  have h2 : 500 + i ≠ 600 := by omega
  have h3 : 500 + i ≠ 601 := by omega
  have h4 : 500 ≤ 500 + i := by omega
  simp only [envOf, h1, h2, h3, h4, Nat.add_sub_cancel_left, ↓reduceIte]

theorem envOf_buf {i : Nat} (hi : i < 100) :
    envOf M0 P B s w0 w1 (400 + i) = BitVec.ofNat 64 (s.mem.readLE (P + 8 * i) 8) := by
  have h1 : ¬ (700 ≤ 400 + i) := by omega
  have h2 : 400 + i ≠ 600 := by omega
  have h3 : 400 + i ≠ 601 := by omega
  have h4 : ¬ (500 ≤ 400 + i) := by omega
  have h5 : 400 ≤ 400 + i := by omega
  simp only [envOf, h1, h2, h3, h4, h5, Nat.add_sub_cancel_left, ↓reduceIte]

theorem envOf_zmm {r j : Nat} (hr : r < 32) (hj : j < 8) :
    envOf M0 P B s w0 w1 (100 + 8 * r + j) = BitVec.ofNat 64 (elem (s.zmm r) 64 j) := by
  have h1 : ¬ (700 ≤ 100 + 8 * r + j) := by omega
  have h2 : 100 + 8 * r + j ≠ 600 := by omega
  have h3 : 100 + 8 * r + j ≠ 601 := by omega
  have h4 : ¬ (500 ≤ 100 + 8 * r + j) := by omega
  have h5 : ¬ (400 ≤ 100 + 8 * r + j) := by omega
  have h6 : (100 + 8 * r + j - 100) / 8 = r := by omega
  have h7 : (100 + 8 * r + j - 100) % 8 = j := by omega
  simp only [envOf, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]

end

theorem ofNat_of_toNat {x : Nat} {w : W} (h : x = w.toNat) : BitVec.ofNat 64 x = w := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, h, Nat.mod_eq_of_lt w.isLt]

theorem toNat_ofNat_elem (x j : Nat) : (BitVec.ofNat 64 (elem x 64 j)).toNat = elem x 64 j := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (elem_lt _ _ _)]

theorem rowReg_lt : ∀ y, y < 5 → rowReg y < 32 := by decide
theorem constRegs_lt : ∀ r, r ∈ constRegs → r < 32 := by decide

/-- The low byte of rcx replaced by 31 (the opmask source). -/
def LoForm (x : W) : Prop :=
  ∃ y : W, x = (y &&& ~~~(BitVec.allOnes 8).setWidth 64) ||| BitVec.ofNat 64 (31 % 256)

theorem LoForm.idem {x : W} (h : LoForm x) :
    (x &&& ~~~(BitVec.allOnes 8).setWidth 64) ||| BitVec.ofNat 64 (31 % 256) = x := by
  obtain ⟨y, rfl⟩ := h; rw [lo_idem]

/-! ## Representation of a segment start state -/

theorem rep_gen {M0 : Memory} {P B : Nat} {s : State} {w0 w1 : W} {R : Nat → G}
    {K : Nat → Option Nat} {cz : Bool} {cv' : Nat → Nat → Nat}
    (hR : ∀ r, r < 16 → r ≠ 4 → s.regs r = (R r).eval (envOf M0 P B s w0 w1) P B)
    (hK : ∀ k m, K k = some m → ∀ j, j < 8 → ExecEVEX.kb s k j = bit m j)
    (hC : cz = true → ∀ r, r ∈ constRegs → ∀ j, j < 8 → elem (s.zmm r) 64 j = cv' r j % 2 ^ 64)
    (hout : ∀ a, (a < P ∨ P + 200 ≤ a) → s.mem.bytes a = M0.bytes a)
    (hreg : s.mem.regions = M0.regions) :
    Rep (ctxOf M0 P B s w0 w1) (Agen R K cz cv') s := by
  refine ⟨hR, rfl, fun r j hr hj => ?_, hK, fun i hi => ?_, hout, hreg⟩
  · simp only [Agen]
    split
    · rename_i h; rw [lit_toNat]; exact hC h.1 r h.2 j hj
    · show _ = (envOf M0 P B s w0 w1 (100 + 8 * r + j)).toNat
      rw [envOf_zmm hr hj, toNat_ofNat_elem]
  · show _ = envOf M0 P B s w0 w1 (400 + i)
    rw [envOf_buf (by omega)]; rfl

/-! ## Reading the checks -/

theorem okOpt_spec {r : Option Abs} {c : Abs → Bool} (h : okOpt r c = true) : ∃ A, r = some A ∧ c A = true := by
  cases r with
  | none => simp [okOpt] at h
  | some A => exact ⟨A, rfl, h⟩

theorem regsOk_spec {A : Abs} {R : Nat → G} {skip : Nat} (h : regsOk A R skip = true) :
    ∀ r, r < 16 → r ≠ 4 → r ≠ skip → A.R r = R r := by
  intro r hr h4 hs
  have := List.all_eq_true.1 h r (List.mem_range.2 hr)
  simpa [h4, hs] using this

theorem constOk_spec {A : Abs} (h : constOk A = true) :
    ∀ r, r ∈ constRegs → ∀ j, j < 8 → A.Z r j = .lit (cv r j) := by
  intro r hr j hj
  have := List.all_eq_true.1 (List.all_eq_true.1 h r hr) j (List.mem_range.2 hj)
  simpa using this

theorem masksOk_spec {A : Abs} (h : masksOk A = true) : ∀ k, k ∈ masks → A.K k = KL k := by
  intro k hk
  have := List.all_eq_true.1 h k hk
  simpa using this

theorem KL_mem {k m : Nat} (h : KL k = some m) : k ∈ masks := by
  unfold KL at h
  by_cases h1 : k = 1
  · subst h1; decide
  by_cases h2 : k = 2
  · subst h2; decide
  by_cases h3 : k = 3
  · subst h3; decide
  by_cases h4 : k = 4
  · subst h4; decide
  by_cases h5 : k = 5
  · subst h5; decide
  simp [h1, h2, h3, h4, h5] at h

theorem rows_spec {A : Abs} {f : Nat → Nat → E}
    (h : ((List.range 5).all fun y => (List.range 5).all fun j => A.Z (rowReg y) j == f y j) = true) :
    ∀ y, y < 5 → ∀ j, j < 5 → A.Z (rowReg y) j = f y j := by
  intro y hy j hj
  have := List.all_eq_true.1 (List.all_eq_true.1 h y (List.mem_range.2 hy)) j (List.mem_range.2 hj)
  simpa using this

/-! ## Facts at the loop heads -/

/-- Facts holding at every point between segments. -/
structure Frame (M0 : Memory) (P F : Nat) (s : State) : Prop where
  rsp : s.regs 4 = BitVec.ofNat 64 F
  rcx : LoForm (s.regs 1)
  ptr : ∀ k, k < 5 → s.regs (7 + k) = BitVec.ofNat 64 (P + 40 * k)
  out : ∀ a, (a < P ∨ P + 200 ≤ a) → s.mem.bytes a = M0.bytes a
  regions : s.mem.regions = M0.regions

/-- The constant registers and the opmasks set up by the constant segment. -/
structure Consts (s : State) : Prop where
  cst : ∀ r, r ∈ constRegs → ∀ j, j < 8 → elem (s.zmm r) 64 j = cv r j % 2 ^ 64
  msk : ∀ k m, KL k = some m → ∀ j, j < 8 → ExecEVEX.kb s k j = bit m j

/-- The five row registers hold the 25 lanes of a. -/
def RowsAre (s : State) (a : Spec.Keccak.State) : Prop :=
  ∀ i, i < 25 → elem (s.zmm (rowReg (i / 5))) 64 (i % 5) = (a[i]!).toNat

/-- After a segment: registers whose start value R described are unchanged. -/
theorem keep {c : Ctx} {A : Abs} {s s' : State} {R : Nat → G} {skip : Nat} (hr : Rep c A s')
    (hok : regsOk A R skip = true) (hR : ∀ r, r < 16 → r ≠ 4 → s.regs r = (R r).eval c.env c.P c.B) :
    ∀ r, r < 16 → r ≠ 4 → r ≠ skip → s'.regs r = s.regs r := by
  intro r h16 h4 hs
  rw [hr.reg r h16 h4, regsOk_spec hok r h16 h4 hs, ← hR r h16 h4]

theorem consts_of {c : Ctx} {A : Abs} {s' : State} (hr : Rep c A s') (hc : constOk A = true)
    (hm : masksOk A = true) : Consts s' := by
  refine ⟨fun r hr' j hj => ?_, fun k m hk j hj => ?_⟩
  · rw [hr.zmm r j (constRegs_lt r hr') hj, constOk_spec hc r hr' j hj, lit_toNat]
  · exact hr.kmask k m (by rw [masksOk_spec hm k (KL_mem hk)]; exact hk) j hj

/-- Row lanes the segment left as their start variables. -/
theorem rows_keep {M0 : Memory} {P B : Nat} {s s' : State} {w0 w1 : W} {A : Abs}
    (hr : Rep (ctxOf M0 P B s w0 w1) A s')
    (hz : ∀ y, y < 5 → ∀ j, j < 5 → A.Z (rowReg y) j = rowVar y j) {a : Spec.Keccak.State}
    (ha : RowsAre s a) : RowsAre s' a := by
  intro i hi
  rw [hr.zmm _ _ (rowReg_lt _ (by omega)) (by omega), hz _ (by omega) _ (by omega)]
  show (envOf M0 P B s w0 w1 (100 + 8 * rowReg (i / 5) + i % 5)).toNat = _
  rw [envOf_zmm (rowReg_lt _ (by omega)) (by omega), toNat_ofNat_elem, ha i hi]

theorem rowVar_eval {M0 : Memory} {P B : Nat} {s : State} {w0 w1 : W} {a : Spec.Keccak.State}
    (ha : RowsAre s a) {i : Nat} (hi : i < 25) :
    (rowVar (i / 5) (i % 5)).eval (envOf M0 P B s w0 w1) = a[i]! := by
  show envOf M0 P B s w0 w1 (100 + 8 * rowReg (i / 5) + i % 5) = _
  rw [envOf_zmm (rowReg_lt _ (by omega)) (by omega)]
  exact ofNat_of_toNat (ha i hi)

/-! ## The caller's setup -/

set_option maxRecDepth 20000 in
theorem rodata_len : rodata.length = 1792 := by rfl

theorem data_facts {m : Memory} (h : program.DataLoaded m) :
    (∃ r ∈ m.regions, r.base ≤ rodataBase ∧ rodataBase + 1792 ≤ r.base + r.size ∧
      r.base + r.size ≤ 2 ^ 48 ∧ r.writable = false) ∧
    ∀ i, i < 1792 → (m.bytes (rodataBase + i)).toNat = rodata.getD i 0 := by
  obtain ⟨hr, hb⟩ := h { name := ".rodata", base := rodataBase, bytes := rodata } (by simp [program])
  refine ⟨?_, fun i hi => ?_⟩
  · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hr
    obtain ⟨r, hm, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := hr
    rw [rodata_len] at h2
    exact ⟨r, hm, h1, h2, h3, h4⟩
  · rw [hb i (by rw [rodata_len]; exact hi), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [rodata_len]; exact hi)]
    rfl

/-- What the caller provides: a writable 200-byte state buffer at P, n / 136 readable 136-byte
input blocks at I, a readable return-address slot at F (= rsp), the buffer disjoint from the
input and the slot, everything below 2^47, and the program's .rodata loaded. -/
structure Setup (P I n F : Nat) (m : Memory) : Prop where
  buf : m.accessible P 200 true = true
  inp : ∀ t, t < n / 136 → m.accessible (I + 136 * t) 136 false = true
  ret : m.accessible F 8 false = true
  bP : P + 224 ≤ 2 ^ 47
  bI : I + 136 * (n / 136) + 48 ≤ 2 ^ 47
  disjI : P + 200 ≤ I ∨ I + 136 * (n / 136) ≤ P
  disjF : F + 8 ≤ P ∨ P + 200 ≤ F
  data : program.DataLoaded m

section
variable {P I n F : Nat} {M0 : Memory}

theorem Setup.ro (h : Setup P I n F M0) :
    M0.accessible rodataBase rodataLen false = true ∧
      (P + 200 ≤ rodataBase ∨ rodataBase + rodataLen ≤ P) ∧
      ∀ i, i < rodataLen → (M0.bytes (rodataBase + i)).toNat = rodata.getD i 0 := by
  obtain ⟨⟨r, hm, hb1, hb2, hb3, hw⟩, hby⟩ := data_facts h.data
  have hP := ((accessible_iff M0 P 200 true).1 h.buf).2 rfl r hm
  rw [hw] at hP
  simp only [Bool.false_eq_true, false_or] at hP
  refine ⟨(accessible_iff M0 _ _ false).2 ⟨⟨r, hm, hb1, by unfold rodataLen; omega, hb3, Or.inl rfl⟩,
    fun h => absurd h (by decide)⟩, by unfold rodataLen; omega, hby⟩

theorem Setup.wfN (h : Setup P I n F M0) {B : Nat} {s : State} {w0 w1 : W}
    (hB : M0.accessible B 136 false = true) (hbB : B + 184 ≤ 2 ^ 47) (hd : P + 200 ≤ B ∨ B + 136 ≤ P) :
    WF cfgN (ctxOf M0 P B s w0 w1) := by
  obtain ⟨ha, hd', hby⟩ := h.ro
  exact ⟨h.buf, hB, h.bP, hbB, hd, ha, hd', hby, fun i hi => envOf_blk (by omega),
    fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

theorem Setup.wfRo (h : Setup P I n F M0) {s : State} {w0 w1 : W} :
    WF cfgN (ctxOf M0 P rodataBase s w0 w1) := by
  obtain ⟨ha, hd', hby⟩ := h.ro
  have hl : rodataLen = 1792 := rfl
  exact h.wfN (accessible_mono _ ha (Nat.le_refl _) (by omega))
    (by unfold rodataBase; omega) (by omega)

theorem Setup.wfX (h : Setup P I n F M0) {t : Nat} (ht : t < n / 136) {s : State} {w0 w1 : W} :
    WF cfgN (ctxOf M0 P (I + 136 * t) s w0 w1) :=
  h.wfN (h.inp t ht) (by have := h.bI; omega) (by have := h.disjI; omega)

theorem rc_addr {k : Nat} (hk : k < 12) :
    ((BitVec.ofNat 64 (2 ^ 64 - 192 + 16 * k)).toNat + rcDisp0) % 2 ^ 64 = rodataBase + (0x640 + 16 * k) ∧
    ((BitVec.ofNat 64 (2 ^ 64 - 192 + 16 * k)).toNat + rcDisp1) % 2 ^ 64 = rodataBase + (0x648 + 16 * k) := by
  rw [BitVec.toNat_ofNat]; unfold rcDisp0 rcDisp1 rodataBase
  simp only [Nat.reducePow]
  constructor <;> omega

/-- The two round constants the body reads in iteration k. -/
def rcW (M0 : Memory) (k : Nat) : W := BitVec.ofNat 64 (M0.readLE (rodataBase + (0x640 + 16 * k)) 8)
def rcW' (M0 : Memory) (k : Nat) : W := BitVec.ofNat 64 (M0.readLE (rodataBase + (0x648 + 16 * k)) 8)

theorem envOf_702 {B : Nat} {s : State} {w0 w1 : W} : envOf M0 P B s w0 w1 702 = s.regs 2 := envOf_reg 2

theorem Setup.wfB (h : Setup P I n F M0) {t k : Nat} (ht : t < n / 136) (hk : k < 12) {s : State}
    (hdx : s.regs 2 = BitVec.ofNat 64 (2 ^ 64 - 192 + 16 * k)) :
    WF cfgB (ctxOf M0 P (I + 136 * t) s (rcW M0 k) (rcW' M0 k)) := by
  obtain ⟨ha, hd', hby⟩ := h.ro
  have hw : WF cfgN (ctxOf M0 P (I + 136 * t) s (rcW M0 k) (rcW' M0 k)) := h.wfX ht
  have hl : rodataLen = 1792 := rfl
  refine ⟨hw.acP, hw.acB, hw.bP, hw.bB, hw.disjPB, ha, hd', hby, fun i hi => envOf_blk (by omega),
    fun _ => ⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_, ?_⟩⟩
  · show M0.accessible (((envOf M0 P (I + 136 * t) s (rcW M0 k) (rcW' M0 k) 702).toNat + rcDisp0) % 2 ^ 64) 8 false = true
    rw [envOf_702, hdx, (rc_addr hk).1]
    exact accessible_mono _ ha (by omega) (by omega)
  · show (((envOf M0 P (I + 136 * t) s (rcW M0 k) (rcW' M0 k) 702).toNat + rcDisp0) % 2 ^ 64) + 8 ≤ P ∨
      P + 200 ≤ (((envOf M0 P (I + 136 * t) s (rcW M0 k) (rcW' M0 k) 702).toNat + rcDisp0) % 2 ^ 64)
    rw [envOf_702, hdx, (rc_addr hk).1]; omega
  · show envOf M0 P (I + 136 * t) s (rcW M0 k) (rcW' M0 k) 600 = BitVec.ofNat 64 (M0.readLE
      (((envOf M0 P (I + 136 * t) s (rcW M0 k) (rcW' M0 k) 702).toNat + rcDisp0) % 2 ^ 64) 8)
    rw [envOf_702, hdx, (rc_addr hk).1, envOf_600]; rfl
  · show M0.accessible (((envOf M0 P (I + 136 * t) s (rcW M0 k) (rcW' M0 k) 702).toNat + rcDisp1) % 2 ^ 64) 8 false = true
    rw [envOf_702, hdx, (rc_addr hk).2]
    exact accessible_mono _ ha (by omega) (by omega)
  · show (((envOf M0 P (I + 136 * t) s (rcW M0 k) (rcW' M0 k) 702).toNat + rcDisp1) % 2 ^ 64) + 8 ≤ P ∨
      P + 200 ≤ (((envOf M0 P (I + 136 * t) s (rcW M0 k) (rcW' M0 k) 702).toNat + rcDisp1) % 2 ^ 64)
    rw [envOf_702, hdx, (rc_addr hk).2]; omega
  · show envOf M0 P (I + 136 * t) s (rcW M0 k) (rcW' M0 k) 601 = BitVec.ofNat 64 (M0.readLE
      (((envOf M0 P (I + 136 * t) s (rcW M0 k) (rcW' M0 k) 702).toNat + rcDisp1) % 2 ^ 64) 8)
    rw [envOf_702, hdx, (rc_addr hk).2, envOf_601]; rfl

set_option maxRecDepth 100000 in
theorem rc_table : ∀ k, k < 12 → BitVec.ofNat 64 (roLE (0x640 + 16 * k) 8) = Spec.Keccak.rc[2 * k]! ∧
    BitVec.ofNat 64 (roLE (0x648 + 16 * k) 8) = Spec.Keccak.rc[2 * k + 1]! := by
  decide +kernel

theorem Setup.rc (h : Setup P I n F M0) {k : Nat} (hk : k < 12) :
    rcW M0 k = Spec.Keccak.rc[2 * k]! ∧ rcW' M0 k = Spec.Keccak.rc[2 * k + 1]! := by
  obtain ⟨_, _, hby⟩ := h.ro
  have hl : rodataLen = 1792 := rfl
  unfold rcW rcW'
  rw [roLE_eq hby 8 _ (by omega), roLE_eq hby 8 _ (by omega)]
  exact rc_table k hk

end

/-! ## Transport of the loop facts -/

section
variable {M0 : Memory} {P F : Nat}

theorem Frame.of_regs {s t : State} (hf : Frame M0 P F s)
    (hr : ∀ r, r < 16 → r ≠ 0 → r ≠ 2 → r ≠ 6 → t.regs r = s.regs r)
    (hout : ∀ a, (a < P ∨ P + 200 ≤ a) → t.mem.bytes a = M0.bytes a)
    (hreg : t.mem.regions = M0.regions) : Frame M0 P F t :=
  ⟨by rw [hr 4 (by decide) (by decide) (by decide) (by decide)]; exact hf.rsp,
   by rw [hr 1 (by decide) (by decide) (by decide) (by decide)]; exact hf.rcx,
   fun k hk => by rw [hr (7 + k) (by omega) (by omega) (by omega) (by omega)]; exact hf.ptr k hk,
   hout, hreg⟩

theorem Frame.of_same {s t : State} (hf : Frame M0 P F s) (hs : Same s t)
    (hr : ∀ r, r < 16 → r ≠ 0 → r ≠ 2 → r ≠ 6 → t.regs r = s.regs r) : Frame M0 P F t :=
  hf.of_regs hr (by rw [hs.mem]; exact hf.out) (by rw [hs.mem]; exact hf.regions)

end

theorem Consts.of_same {s t : State} (hc : Consts s) (hs : Same s t) : Consts t :=
  ⟨fun r hr j hj => by rw [hs.zmm]; exact hc.cst r hr j hj,
   fun k m hk j hj => by rw [hs.kb]; exact hc.msk k m hk j hj⟩

theorem RowsAre.of_same {s t : State} {a : Spec.Keccak.State} (h : RowsAre s a) (hs : Same s t) :
    RowsAre t a := fun i hi => by rw [hs.zmm]; exact h i hi

theorem iter_zero (a : Spec.Keccak.State) : iter 0 a = a := rfl

/-! ## The segments -/

section
variable {P I n F : Nat} {M0 : Memory} {ret : Nat}

/-- Offsets 0 to 74: rows loaded from the buffer, rax = n, rcx low byte 31, row pointers. -/
theorem prologue (h : Setup P I n F M0) (hret : OutCode ret) {s : State} (hmem : s.mem = M0)
    (hrip : s.rip = BitVec.ofNat 64 base) (hrdi : s.regs 7 = BitVec.ofNat 64 P)
    (hrdx : s.regs 2 = BitVec.ofNat 64 n) (hrsp : s.regs 4 = BitVec.ofNat 64 F) :
    ∃ j s', Program.Steps (program.withExit ret) s j s' ∧ s'.rip = BitVec.ofNat 64 (base + 74) ∧
      Frame M0 P F s' ∧ RowsAre s' (lanesAt M0 P) ∧ s'.regs 0 = BitVec.ofNat 64 n ∧
      s'.regs 6 = s.regs 6 := by
  obtain ⟨A, hA, hc⟩ := okOpt_spec checkP_ok
  have hw : WF cfgN (ctxOf M0 P rodataBase s 0 0) := h.wfRo
  have hrep : Rep (ctxOf M0 P rodataBase s 0 0) (Agen RP noK false zcv) s := by
    refine rep_gen (fun r _ _ => ?_) (fun k m hk => by simp [noK] at hk) (fun h => by simp at h)
      (fun a _ => by rw [hmem]) (by rw [hmem])
    by_cases h7 : r = 7
    · subst h7; show s.regs 7 = BitVec.ofNat 64 (P + 0); rw [hrdi, Nat.add_zero]
    · simp only [RP, h7, ↓reduceIte]; exact (envOf_reg r).symm
  obtain ⟨j, s', hs, hr, hrip'⟩ :=
    runA_sound hw hret 100 0 _ A s hA hrep (by rw [Nat.add_zero]; exact hrip)
  simp only [checkP, Bool.and_eq_true] at hc
  obtain ⟨⟨hregs, hk1⟩, hrows⟩ := hc
  have hR : ∀ r, r < 16 → r ≠ 4 → s'.regs r = (RP' r).eval (envOf M0 P rodataBase s 0 0) P rodataBase :=
    fun r h16 h4 => by
      rw [hr.reg r h16 h4]
      by_cases h4' : r = 4
      · exact absurd h4' h4
      · rw [regsOk_spec hregs r h16 h4 h4']; rfl
  have hp : ∀ k, k < 5 → RP' (7 + k) = .ptr 0 (40 * k) := by decide
  refine ⟨j, s', hs, hrip', ⟨?_, ?_, fun k hk => ?_, hr.out, hr.regions⟩, fun i hi => ?_, ?_, ?_⟩
  · rw [hr.rsp]; exact hrsp
  · refine ⟨s.regs 1, ?_⟩
    rw [hR 1 (by decide) (by decide)]
    show (envOf M0 P rodataBase s 0 0 (700 + 1) &&& _) ||| _ = _
    rw [envOf_reg]
  · rw [hR (7 + k) (by omega) (by omega), hp k hk]; rfl
  · rw [hr.zmm _ _ (rowReg_lt _ (by omega)) (by omega), rows_spec hrows _ (by omega) _ (by omega)]
    show (envOf M0 P rodataBase s 0 0 (400 + 5 * (i / 5) + i % 5)).toNat = _
    rw [show 400 + 5 * (i / 5) + i % 5 = 400 + i by omega, envOf_buf (by omega), lanesAt_get _ _ hi,
      hmem]
  · rw [hR 0 (by decide) (by decide)]
    show envOf M0 P rodataBase s 0 0 (700 + 2) = _
    rw [envOf_reg, hrdx]
  · rw [hR 6 (by decide) (by decide)]
    exact envOf_reg 6

/-- Offsets 114 to 352: the permutation constants and opmasks. -/
theorem setup_seg (h : Setup P I n F M0) (hret : OutCode ret) {s : State}
    (hrip : s.rip = BitVec.ofNat 64 (base + 114)) (hf : Frame M0 P F s) {a : Spec.Keccak.State}
    (ha : RowsAre s a) :
    ∃ j s', Program.Steps (program.withExit ret) s j s' ∧ s'.rip = BitVec.ofNat 64 (base + 352) ∧
      Frame M0 P F s' ∧ Consts s' ∧ RowsAre s' a ∧ (∀ r, r < 16 → r ≠ 2 → s'.regs r = s.regs r) := by
  obtain ⟨A, hA, hc⟩ := okOpt_spec checkS_ok
  have hw : WF cfgN (ctxOf M0 P rodataBase s 0 0) := h.wfRo
  have hR : ∀ r, r < 16 → r ≠ 4 → s.regs r = (RS r).eval (envOf M0 P rodataBase s 0 0) P rodataBase := by
    intro r _ _
    by_cases h1 : r = 1
    · subst h1
      show s.regs 1 = (envOf M0 P rodataBase s 0 0 (700 + 1) &&& _) ||| _
      rw [envOf_reg]; exact hf.rcx.idem.symm
    · simp only [RS, h1, ↓reduceIte]; exact (envOf_reg r).symm
  have hrep : Rep (ctxOf M0 P rodataBase s 0 0) (Agen RS noK false zcv) s :=
    rep_gen hR (fun k m hk => by simp [noK] at hk) (fun h => by simp at h) hf.out hf.regions
  obtain ⟨j, s', hs, hr, hrip'⟩ := runA_sound hw hret 100 114 _ A s hA hrep hrip
  simp only [checkS, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hregs, hm⟩, hcst⟩, hrows⟩ := hc
  have kp := keep hr hregs hR
  have kp' : ∀ r, r < 16 → r ≠ 2 → s'.regs r = s.regs r := fun r h16 h2 =>
    if h4 : r = 4 then by subst h4; exact hr.rsp else kp r h16 h4 h2
  exact ⟨j, s', hs, hrip', hf.of_regs (fun r h16 _ h2 _ => kp' r h16 h2) hr.out hr.regions,
    consts_of hr hcst hm, rows_keep hr (rows_spec hrows) ha, kp'⟩

/-- Offsets 352 to 432: XOR block t into the rate lanes; rdx = -192. -/
theorem xor_seg (h : Setup P I n F M0) (hret : OutCode ret) {t : Nat} (ht : t < n / 136) {s : State}
    (hrip : s.rip = BitVec.ofNat 64 (base + 352)) (hf : Frame M0 P F s) (hc : Consts s)
    {a : Spec.Keccak.State} (ha : RowsAre s a) (hsi : s.regs 6 = BitVec.ofNat 64 (I + 136 * t)) :
    ∃ j s', Program.Steps (program.withExit ret) s j s' ∧ s'.rip = BitVec.ofNat 64 (base + 432) ∧
      Frame M0 P F s' ∧ Consts s' ∧ RowsAre s' (xorBlock a (blockW M0 I t)) ∧
      s'.regs 2 = BitVec.ofNat 64 (2 ^ 64 - 192 + 16 * 0) ∧
      (∀ r, r < 16 → r ≠ 2 → s'.regs r = s.regs r) := by
  obtain ⟨A, hA, hcX⟩ := okOpt_spec checkX_ok
  have hw : WF cfgN (ctxOf M0 P (I + 136 * t) s 0 0) := h.wfX ht
  have hR : ∀ r, r < 16 → r ≠ 4 → s.regs r = (RX r).eval (envOf M0 P (I + 136 * t) s 0 0) P (I + 136 * t) := by
    intro r _ _
    by_cases h6 : r = 6
    · subst h6; show s.regs 6 = BitVec.ofNat 64 (I + 136 * t + 0); rw [hsi, Nat.add_zero]
    · simp only [RX, h6, ↓reduceIte]; exact (envOf_reg r).symm
  have hrep : Rep (ctxOf M0 P (I + 136 * t) s 0 0) (Agen RX KL true cv) s :=
    rep_gen hR hc.msk (fun _ => hc.cst) hf.out hf.regions
  obtain ⟨j, s', hs, hr, hrip'⟩ := runA_sound hw hret 100 352 _ A s hA hrep hrip
  simp only [checkX, Bool.and_eq_true] at hcX
  obtain ⟨⟨⟨⟨hregs, h2⟩, hm⟩, hcst⟩, hrows⟩ := hcX
  have kp := keep hr hregs hR
  have kp' : ∀ r, r < 16 → r ≠ 2 → s'.regs r = s.regs r := fun r h16 h2 =>
    if h4 : r = 4 then by subst h4; exact hr.rsp else kp r h16 h4 h2
  have h2' : A.R 2 = .lit (2 ^ 64 - 192) := by simpa using h2
  have hx : ∀ i, i < 25 → (xE (i / 5) (i % 5)).eval (envOf M0 P (I + 136 * t) s 0 0) =
      (xorBlock a (blockW M0 I t))[i]! := by
    intro i hi
    rw [xorBlock_get _ _ hi]
    have e : 5 * (i / 5) + i % 5 = i := by omega
    unfold xE
    by_cases hy : i / 5 < 4
    · simp only [hy, ↓reduceIte, e]
      by_cases h17 : i < 17
      · simp only [h17, ↓reduceIte, E.eval]
        rw [rowVar_eval ha hi, show 500 + 5 * (i / 5) + i % 5 = 500 + i by omega, envOf_blk (by omega)]
        rfl
      · simp only [h17, ↓reduceIte, E.eval]
        rw [rowVar_eval ha hi]
        exact BitVec.xor_zero
    · have h17 : ¬ i < 17 := by omega
      simp only [hy, h17, ↓reduceIte]; exact rowVar_eval ha hi
  refine ⟨j, s', hs, hrip', hf.of_regs (fun r h16 _ h2 _ => kp' r h16 h2) hr.out hr.regions,
    consts_of hr hcst hm, fun i hi => ?_, ?_, kp'⟩
  · rw [hr.zmm _ _ (rowReg_lt _ (by omega)) (by omega), rows_spec hrows _ (by omega) _ (by omega)]
    exact congrArg BitVec.toNat (hx i hi)
  · rw [hr.reg 2 (by decide) (by decide), h2']; rfl

/-- Offsets 432 to 1108 and the round counter: two rounds. -/
theorem body_step (h : Setup P I n F M0) (hret : OutCode ret) {t k : Nat} (ht : t < n / 136) (hk : k < 12)
    {a0 : Spec.Keccak.State} {s : State} (hrip : s.rip = BitVec.ofNat 64 (base + 432))
    (hf : Frame M0 P F s) (hc : Consts s) (ha : RowsAre s (iter (2 * k) a0))
    (hdx : s.regs 2 = BitVec.ofNat 64 (2 ^ 64 - 192 + 16 * k)) :
    ∃ j s', Program.Steps (program.withExit ret) s j s' ∧
      s'.rip = BitVec.ofNat 64 (base + if k + 1 = 12 then 1118 else 432) ∧
      Frame M0 P F s' ∧ Consts s' ∧ RowsAre s' (iter (2 * (k + 1)) a0) ∧
      s'.regs 2 = BitVec.ofNat 64 (2 ^ 64 - 192 + 16 * (k + 1)) ∧
      (∀ r, r < 16 → r ≠ 2 → s'.regs r = s.regs r) := by
  obtain ⟨A, hA, hcB⟩ := okOpt_spec checkB_ok
  have hw : WF cfgB (ctxOf M0 P (I + 136 * t) s (rcW M0 k) (rcW' M0 k)) := h.wfB ht hk hdx
  have hR : ∀ r, r < 16 → r ≠ 4 →
      s.regs r = (RB r).eval (envOf M0 P (I + 136 * t) s (rcW M0 k) (rcW' M0 k)) P (I + 136 * t) :=
    fun r _ _ => (envOf_reg r).symm
  have hrep : Rep (ctxOf M0 P (I + 136 * t) s (rcW M0 k) (rcW' M0 k)) (Agen RB KL true cv) s :=
    rep_gen hR hc.msk (fun _ => hc.cst) hf.out hf.regions
  obtain ⟨j1, s1, p1, hr, hrip1⟩ := runA_sound hw hret 400 432 _ A s hA hrep hrip
  simp only [checkB, Bool.and_eq_true] at hcB
  obtain ⟨⟨⟨hregs, hm⟩, hcst⟩, hrows⟩ := hcB
  have kp := keep hr hregs hR
  have kp' : ∀ r, r < 16 → s1.regs r = s.regs r := fun r h16 =>
    if h4 : r = 4 then by subst h4; exact hr.rsp else kp r h16 h4 h4
  have hrc := h.rc hk
  have rows1 : RowsAre s1 (iter (2 * (k + 1)) a0) := by
    intro i hi
    have hz : E.norm (A.Z (rowReg (i / 5)) (i % 5)) = E.norm (roundE (roundE LB (.var 600)) (.var 601) i) := by
      simpa using List.all_eq_true.1 hrows i (List.mem_range.2 hi)
    rw [hr.zmm _ _ (rowReg_lt _ (by omega)) (by omega), ← E.norm_eval _ (A.Z _ _), hz, E.norm_eval]
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, iter_succ _ (by omega), iter_succ _ (by omega)]
    refine congrArg BitVec.toNat ?_
    refine eval_roundE25 (fun j hj => ?_) ?_ i hi
    · refine eval_roundE25 (fun j' hj' => ?_) ?_ j hj
      · simp only [LB, hj', ↓reduceIte]; exact rowVar_eval ha hj'
      · show envOf M0 P (I + 136 * t) s (rcW M0 k) (rcW' M0 k) 600 = _
        rw [envOf_600]; exact hrc.1
    · show envOf M0 P (I + 136 * t) s (rcW M0 k) (rcW' M0 k) 601 = _
      rw [envOf_601]; exact hrc.2
  obtain ⟨j2, s2, p2, q2, hdx2, ho2, hrip2⟩ :=
    round_tail hret hk s1 hrip1 (by rw [kp' 2 (by decide)]; exact hdx)
  have ko : ∀ r, r < 16 → r ≠ 2 → s2.regs r = s.regs r := fun r h16 h2 => by
    rw [ho2 r h2, kp' r h16]
  exact ⟨_, s2, p1.trans p2, hrip2,
    hf.of_regs (fun r h16 _ h2 _ => ko r h16 h2)
      (by rw [q2.mem]; exact hr.out) (by rw [q2.mem]; exact hr.regions),
    (consts_of hr hcst hm).of_same q2, rows1.of_same q2, hdx2, ko⟩

end

/-! ## The loops -/

section
variable {P I n F : Nat} {M0 : Memory} {ret : Nat}

/-- The twelve double-round iterations of one block (offsets 432 to 1118). -/
theorem body_loop (h : Setup P I n F M0) (hret : OutCode ret) {t : Nat} (ht : t < n / 136)
    (a0 : Spec.Keccak.State) : ∀ d k (s : State), k + d + 1 = 12 →
      s.rip = BitVec.ofNat 64 (base + 432) → Frame M0 P F s → Consts s →
      RowsAre s (iter (2 * k) a0) → s.regs 2 = BitVec.ofNat 64 (2 ^ 64 - 192 + 16 * k) →
      ∃ j s', Program.Steps (program.withExit ret) s j s' ∧ s'.rip = BitVec.ofNat 64 (base + 1118) ∧
        Frame M0 P F s' ∧ Consts s' ∧ RowsAre s' (iter 24 a0) ∧
        (∀ r, r < 16 → r ≠ 2 → s'.regs r = s.regs r) := by
  intro d
  induction d with
  | zero =>
    intro k s hkd hrip hf hc ha hdx
    obtain ⟨j, s', p, hrip', hf', hc', ha', -, ko⟩ :=
      body_step h hret ht (show k < 12 by omega) hrip hf hc ha hdx
    have e : (if k + 1 = 12 then 1118 else 432) = 1118 := by simp [show k + 1 = 12 by omega]
    rw [e] at hrip'
    rw [show 2 * (k + 1) = 24 by omega] at ha'
    exact ⟨j, s', p, hrip', hf', hc', ha', ko⟩
  | succ d ih =>
    intro k s hkd hrip hf hc ha hdx
    obtain ⟨j, s', p, hrip', hf', hc', ha', hdx', ko⟩ :=
      body_step h hret ht (show k < 12 by omega) hrip hf hc ha hdx
    have e : (if k + 1 = 12 then 1118 else 432) = 432 := by simp [show k + 1 ≠ 12 by omega]
    rw [e] at hrip'
    obtain ⟨j2, s2, p2, hrip2, hf2, hc2, ha2, ko2⟩ := ih (k + 1) s' (by omega) hrip' hf' hc' ha' hdx'
    exact ⟨_, s2, p.trans p2, hrip2, hf2, hc2, ha2, fun r h16 h2 => (ko2 r h16 h2).trans (ko r h16 h2)⟩

theorem bound_I (h : Setup P I n F M0) : I + 136 * (n / 136) < 2 ^ 64 := by
  have := h.bI
  have e : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have e2 : (2 : Nat) ^ 47 = 140737488355328 := rfl
  rw [e2] at this; rw [e]; omega

/-- One block (offsets 352 to 1134 or back to 352): XOR it in and permute. -/
theorem block_step (h : Setup P I n F M0) (hret : OutCode ret) {t : Nat} (ht : t < n / 136) {s : State}
    (hrip : s.rip = BitVec.ofNat 64 (base + 352)) (hf : Frame M0 P F s) (hc : Consts s)
    {a : Spec.Keccak.State} (ha : RowsAre s a) (hsi : s.regs 6 = BitVec.ofNat 64 (I + 136 * t))
    (hax : s.regs 0 = BitVec.ofNat 64 (I + 136 * (n / 136))) :
    ∃ j s', Program.Steps (program.withExit ret) s j s' ∧
      s'.rip = BitVec.ofNat 64 (base + if t + 1 = n / 136 then 1134 else 352) ∧
      Frame M0 P F s' ∧ Consts s' ∧ RowsAre s' (Spec.Keccak.permute (xorBlock a (blockW M0 I t))) ∧
      s'.regs 6 = BitVec.ofNat 64 (I + 136 * (t + 1)) ∧
      s'.regs 0 = BitVec.ofNat 64 (I + 136 * (n / 136)) := by
  obtain ⟨j1, s1, p1, hrip1, hf1, hc1, ha1, hdx1, ko1⟩ := xor_seg h hret ht hrip hf hc ha hsi
  obtain ⟨j2, s2, p2, hrip2, hf2, hc2, ha2, ko2⟩ := body_loop h hret ht (xorBlock a (blockW M0 I t))
    11 0 s1 rfl hrip1 hf1 hc1 (by rw [Nat.mul_zero, iter_zero]; exact ha1) hdx1
  obtain ⟨j3, s3, p3, q3, hsi3, ho3, hrip3⟩ := block_tail hret ht (bound_I h) s2 hrip2
    (by rw [ko2 6 (by decide) (by decide), ko1 6 (by decide) (by decide)]; exact hsi)
    (by rw [ko2 0 (by decide) (by decide), ko1 0 (by decide) (by decide)]; exact hax)
  refine ⟨_, s3, p1.trans (p2.trans p3), hrip3, hf2.of_same q3 (fun r _ _ _ h6 => ho3 r h6),
    hc2.of_same q3, ?_, hsi3, ?_⟩
  · rw [← iter_24]; exact ha2.of_same q3
  · rw [ho3 0 (by decide), ko2 0 (by decide) (by decide), ko1 0 (by decide) (by decide)]; exact hax

/-- All n / 136 blocks, from block t on. -/
theorem blocks_loop (h : Setup P I n F M0) (hret : OutCode ret) (a0 : Spec.Keccak.State) :
    ∀ d t (s : State), t + d + 1 = n / 136 → s.rip = BitVec.ofNat 64 (base + 352) →
      Frame M0 P F s → Consts s → RowsAre s (absorbN M0 I a0 t) →
      s.regs 6 = BitVec.ofNat 64 (I + 136 * t) → s.regs 0 = BitVec.ofNat 64 (I + 136 * (n / 136)) →
      ∃ j s', Program.Steps (program.withExit ret) s j s' ∧ s'.rip = BitVec.ofNat 64 (base + 1134) ∧
        Frame M0 P F s' ∧ RowsAre s' (absorbN M0 I a0 (n / 136)) := by
  intro d
  induction d with
  | zero =>
    intro t s htd hrip hf hc ha hsi hax
    obtain ⟨j, s', p, hrip', hf', -, ha', -, -⟩ := block_step h hret (show t < n / 136 by omega) hrip hf hc ha hsi hax
    have e : (if t + 1 = n / 136 then 1134 else 352) = 1134 := by simp [show t + 1 = n / 136 by omega]
    rw [e] at hrip'
    refine ⟨j, s', p, hrip', hf', ?_⟩
    rw [← show t + 1 = n / 136 by omega]; exact ha'
  | succ d ih =>
    intro t s htd hrip hf hc ha hsi hax
    obtain ⟨j, s', p, hrip', hf', hc', ha', hsi', hax'⟩ :=
      block_step h hret (show t < n / 136 by omega) hrip hf hc ha hsi hax
    have e : (if t + 1 = n / 136 then 1134 else 352) = 352 := by simp [show t + 1 ≠ n / 136 by omega]
    rw [e] at hrip'
    obtain ⟨j2, s2, p2, hrip2, hf2, ha2⟩ := ih (t + 1) s' (by omega) hrip' hf' hc' ha' hsi' hax'
    exact ⟨_, s2, p.trans p2, hrip2, hf2, ha2⟩

/-- Offsets 1134 to 1171: the rows stored back to the buffer. -/
theorem epilogue (h : Setup P I n F M0) (hret : OutCode ret) {s : State}
    (hrip : s.rip = BitVec.ofNat 64 (base + 1134)) (hf : Frame M0 P F s) {a : Spec.Keccak.State}
    (ha : RowsAre s a) :
    ∃ j s', Program.Steps (program.withExit ret) s j s' ∧ s'.rip = BitVec.ofNat 64 (base + 1171) ∧
      (∀ i, i < 25 → BitVec.ofNat 64 (s'.mem.readLE (P + 8 * i) 8) = a[i]!) ∧
      s'.regs 4 = BitVec.ofNat 64 F ∧
      (∀ x, (x < P ∨ P + 200 ≤ x) → s'.mem.bytes x = M0.bytes x) ∧ s'.mem.regions = M0.regions := by
  obtain ⟨A, hA, hcE⟩ := okOpt_spec checkE_ok
  have hw : WF cfgN (ctxOf M0 P rodataBase s 0 0) := h.wfRo
  have hR : ∀ r, r < 16 → r ≠ 4 → s.regs r = (RE r).eval (envOf M0 P rodataBase s 0 0) P rodataBase := by
    intro r _ _
    by_cases h1 : r = 1
    · subst h1
      show s.regs 1 = (envOf M0 P rodataBase s 0 0 (700 + 1) &&& _) ||| _
      rw [envOf_reg]; exact hf.rcx.idem.symm
    by_cases h7 : 7 ≤ r ∧ r ≤ 11
    · have e : RE r = .ptr 0 (40 * (r - 7)) := by simp only [RE, h1, h7, ↓reduceIte, and_self]
      rw [e]
      show s.regs r = BitVec.ofNat 64 (P + 40 * (r - 7))
      have := hf.ptr (r - 7) (by omega)
      rwa [show 7 + (r - 7) = r by omega] at this
    · have e : RE r = .v (700 + r) := by simp only [RE, h1, h7, ↓reduceIte]
      rw [e]; exact (envOf_reg r).symm
  have hrep : Rep (ctxOf M0 P rodataBase s 0 0) (Agen RE noK false zcv) s :=
    rep_gen hR (fun k m hk => by simp [noK] at hk) (fun h => by simp at h) hf.out hf.regions
  obtain ⟨j, s', hs, hr, hrip'⟩ := runA_sound hw hret 100 1134 _ A s hA hrep hrip
  refine ⟨j, s', hs, hrip', fun i hi => ?_, by rw [hr.rsp]; exact hf.rsp, hr.out, hr.regions⟩
  have hm : A.M i = rowVar (i / 5) (i % 5) := by
    simpa using List.all_eq_true.1 hcE i (List.mem_range.2 hi)
  have hb := hr.buf i hi
  rw [hm] at hb
  exact hb.trans (rowVar_eval ha hi)

end

/-! ## The headline theorem -/

theorem arr_eq {a b : Array W} (ha : a.size = 25) (hb : b.size = 25)
    (h : ∀ i, i < 25 → a[i]! = b[i]!) : a = b := by
  apply Array.ext (ha.trans hb.symm)
  intro i h1 h2
  have := h i (ha ▸ h1)
  rwa [getElem!_pos a i h1, getElem!_pos b i h2] at this

/-- **absorb, run on the Janus x86-64 semantics, absorbs n / 136 blocks into the state.**

Called with rip at the function, rdi = P (the 200-byte state), rsi = I (the input), rdx = n
(its length in bytes), and the return address at [rsp] = [F], under the caller's Setup, the
function returns to that address without faulting. On return the buffer holds the
specification's absorb of the n / 136 full 136-byte blocks of the input (each XORed into the
first 17 lanes, then Keccak-f[1600]), rsp has popped the return address, and no byte outside
the buffer and no memory region has changed. -/
theorem absorb_correct (s0 : State) (P I n F : Nat) (hS : Setup P I n F s0.mem)
    (hrip : s0.rip = BitVec.ofNat 64 base) (hrdi : s0.regs 7 = BitVec.ofNat 64 P)
    (hrsi : s0.regs 6 = BitVec.ofNat 64 I) (hrdx : s0.regs 2 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    (hrsp : s0.regs 4 = BitVec.ofNat 64 F)
    (hret : OutCode (s0.mem.readLE F 8)) (hret47 : s0.mem.readLE F 8 < 2 ^ 47) :
    ∃ k s', (program.withExit (s0.mem.readLE F 8)).run k s0 = .ok (.returned s') ∧
      lanesAt s'.mem P = absorbN s0.mem I (lanesAt s0.mem P) (n / 136) ∧
      s'.rip = BitVec.ofNat 64 (s0.mem.readLE F 8) ∧
      s'.regs 4 = BitVec.ofNat 64 (F + 8) ∧
      (∀ a, (a < P ∨ P + 200 ≤ a) → s'.mem.bytes a = s0.mem.bytes a) ∧
      s'.mem.regions = s0.mem.regions := by
  obtain ⟨j1, s1, p1, hrip1, hf1, ha1, hax1, hsi1⟩ := prologue hS hret rfl hrip hrdi hrdx hrsp
  obtain ⟨j2, s2, p2, q2, ho2, hif⟩ := prefix_steps hret s1 hrip1
  have hn1 : (s1.regs 0).toNat = n := by rw [hax1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  rw [hn1] at hif
  have hf2 : Frame s0.mem P F s2 := hf1.of_same q2 (fun r _ h0 h2 _ => ho2 r h0 h2)
  have ha2 : RowsAre s2 (lanesAt s0.mem P) := ha1.of_same q2
  have main : ∃ j s3, Program.Steps (program.withExit (s0.mem.readLE F 8)) s2 j s3 ∧
      s3.rip = BitVec.ofNat 64 (base + 1134) ∧ Frame s0.mem P F s3 ∧
      RowsAre s3 (absorbN s0.mem I (lanesAt s0.mem P) (n / 136)) := by
    split at hif
    next hq => exact ⟨0, s2, .refl s2, hif, hf2, by rw [hq]; exact ha2⟩
    next hq =>
      obtain ⟨j3, s3, p3, hrip3, hf3, hc3, ha3, ko3⟩ := setup_seg hS hret hif.1 hf2 ha2
      have hax3 : s3.regs 0 = BitVec.ofNat 64 (I + 136 * (n / 136)) := by
        rw [ko3 0 (by decide) (by decide), hif.2, hsi1, hrsi, BitVec.ofNat_add_ofNat, Nat.add_comm]
      have hsi3 : s3.regs 6 = BitVec.ofNat 64 (I + 136 * 0) := by
        rw [ko3 6 (by decide) (by decide), ho2 6 (by decide) (by decide), hsi1, hrsi, Nat.mul_zero,
          Nat.add_zero]
      obtain ⟨j4, s4, p4, hrip4, hf4, ha4⟩ := blocks_loop hS hret (lanesAt s0.mem P) (n / 136 - 1) 0 s3
        (by omega) hrip3 hf3 hc3 ha3 hsi3 hax3
      exact ⟨_, s4, p3.trans p4, hrip4, hf4, ha4⟩
  obtain ⟨j3, s3, p3, hrip3, hf3, ha3⟩ := main
  obtain ⟨j4, s4, p4, hrip4, hbuf4, hsp4, hout4, hreg4⟩ := epilogue hS hret hrip3 hf3 ha3
  have hFb := accessible_bound s0.mem hS.ret
  have e48 : (2 : Nat) ^ 48 = 281474976710656 := rfl
  have e64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have e47 : (2 : Nat) ^ 47 = 140737488355328 := rfl
  rw [e48] at hFb
  have hacc : s4.mem.accessible F 8 false = true := by rw [accessible_congr hreg4]; exact hS.ret
  have hv : s4.mem.readLE F 8 = s0.mem.readLE F 8 :=
    readLE_congr (fun i hi => hout4 (F + i) (by have := hS.disjF; omega))
  have hst := st1171 s4 F _ hsp4 (by rw [e64]; omega) hacc hv hret47
  have hsteps := p1.trans (p2.trans (p3.trans (p4.trans (single_at hret (by decide) hrip4 hst))))
  refine ⟨_, _, Program.run_steps_exit hsteps ?_, ?_, rfl, ?_, hout4, hreg4⟩
  · simp only [State.setRip, Program.exitAddr_withExit, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by rw [e47] at hret47; rw [e64]; omega)
  · refine arr_eq (lanesAt_size _ _) (absorbN_size (lanesAt_size _ _) _) (fun i hi => ?_)
    rw [lanesAt_get _ _ hi]
    exact hbuf4 i hi
  · simp only [State.setRip, State.setReg, ↓reduceIte]
    rw [hsp4]
    apply BitVec.eq_of_toNat_eq
    have h8 : (8 : W).toNat = 8 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h8]
    rw [e64]
    omega

end KeccakAvx
