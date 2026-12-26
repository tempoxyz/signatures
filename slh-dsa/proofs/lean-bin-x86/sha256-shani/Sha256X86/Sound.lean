/-
Soundness of the abstract interpreter (runA) against the Janus x86-64 semantics.
-/
import Sha256X86.Machine
import Sha256X86.Rules
import Janus.Arm64.MemoryLemmas

namespace Sha256X86
open Spec Spec.SHA256
open Janus.Arm64 Janus.Amd64 Janus.Amd64.ExecCrypto
open Janus.Arm64.Memory

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The concrete facts a run is interpreted against. -/
structure Ctx where
  /-- The state buffer (eight little-endian words), rdi. -/
  D : Nat
  /-- The 64-byte block, rsi. -/
  B : Nat
  /-- Memory at entry. -/
  m0 : Janus.Arm64.Memory
  /-- The incoming state and block, as the specification sees them. -/
  st : List Word
  blk : Bytes
  /-- The general-purpose registers (never written by the code before ret). -/
  R : Nat → Janus.Amd64.W64

structure WF (c : Ctx) : Prop where
  acD : c.m0.accessible c.D 32 true = true
  acB : c.m0.accessible c.B 64 false = true
  disj : c.B + 64 ≤ c.D ∨ c.D + 32 ≤ c.B
  acR : c.m0.accessible rodataBase 272 false = true
  rdisj : c.D + 32 ≤ rodataBase ∨ rodataBase + 272 ≤ c.D
  rod : ∀ i, i < 272 → (c.m0.bytes (rodataBase + i)).toNat = rodata.getD i 0
  rdi : c.R 7 = BitVec.ofNat 64 c.D
  rsi : c.R 6 = BitVec.ofNat 64 c.B
  stv : ∀ j, j < 8 → c.m0.readLE (c.D + 4 * j) 4 = (c.st[j]!).toNat
  blkv : ∀ i, i < 16 → bswap32 (c.m0.readLE (c.B + 4 * i) 4) = (word c.blk (4 * i)).toNat

/-- The meaning of an atom. -/
def val (c : Ctx) : T → Nat
  | .lit n => n
  | .a i => (aV c.st c.blk i).toNat
  | .e i => (eV c.st c.blk i).toNat
  | .raw i => c.m0.readLE (c.B + 4 * i) 4
  | .w i => ((schedule c.blk)[i]!).toNat
  | .wk i => (K[i]! + (schedule c.blk)[i]!).toNat
  | .m1 i => ((schedule c.blk)[i]! + ssig0 (schedule c.blk)[i + 1]!).toNat
  | .m1p i => ((schedule c.blk)[i]! + ssig0 (schedule c.blk)[i + 1]! + (schedule c.blk)[i + 9]!).toNat
  | .oa i => (aV c.st c.blk i + aV c.st c.blk (i + 64)).toNat
  | .oe i => (eV c.st c.blk i + eV c.st c.blk (i + 64)).toNat
  | .junk => 0

def TSat (c : Ctx) (t : T) (n : Nat) : Prop := t = .junk ∨ n = val c t

def VSat (c : Ctx) (v : V) (x : Nat) : Prop := ∀ j, j < 4 → TSat c (v.get j) (elem x 32 j)

structure Rep (c : Ctx) (A : Abs) (s : Janus.Amd64.State) : Prop where
  regs : s.regs = c.R
  xmm : ∀ n, VSat c (A.x n) (s.xmm n).toNat
  d0 : VSat c A.d0 (s.mem.readLE c.D 16)
  d1 : VSat c A.d1 (s.mem.readLE (c.D + 16) 16)
  out : ∀ a, (a < c.D ∨ c.D + 32 ≤ a) → s.mem.bytes a = c.m0.bytes a
  regions : s.mem.regions = c.m0.regions

/-! ## Basic facts -/

theorem TSat.eq {c : Ctx} {t : T} {n : Nat} (h : TSat c t n) (ht : t ≠ .junk) : n = val c t := by
  rcases h with h | h
  · exact absurd h ht
  · exact h

theorem TSat.junk (c : Ctx) (n : Nat) : TSat c .junk n := Or.inl rfl

theorem VSat_junk (c : Ctx) (x : Nat) : VSat c junkV x := by
  intro j hj
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ => exact Or.inl rfl

theorem get_ofFn (f : Nat → T) {j : Nat} (hj : j < 4) : (V.ofFn f).get j = f j := by
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem VSat_ofFn {c : Ctx} {f : Nat → T} {x : Nat} (h : ∀ j, j < 4 → TSat c (f j) (elem x 32 j)) :
    VSat c (V.ofFn f) x := fun j hj => by rw [get_ofFn f hj]; exact h j hj

theorem VSat_mk {c : Ctx} {t0 t1 t2 t3 : T} {x : Nat} (h0 : TSat c t0 (elem x 32 0))
    (h1 : TSat c t1 (elem x 32 1)) (h2 : TSat c t2 (elem x 32 2)) (h3 : TSat c t3 (elem x 32 3)) :
    VSat c ⟨t0, t1, t2, t3⟩ x := by
  intro j hj
  match j, hj with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

theorem VSat.congr {c : Ctx} {v : V} {x y : Nat} (h : VSat c v x)
    (he : ∀ j, j < 4 → elem y 32 j = elem x 32 j) : VSat c v y :=
  fun j hj => by rw [he j hj]; exact h j hj

theorem elem_mod128 (x : Nat) {j : Nat} (hj : j < 4) : elem (x % 2 ^ 128) 32 j = elem x 32 j :=
  elem_mod_two_pow (by omega)

theorem elem_ofNat128 (x : Nat) {j : Nat} (hj : j < 4) :
    elem (BitVec.ofNat 128 x).toNat 32 j = elem x 32 j := by
  rw [BitVec.toNat_ofNat, elem_mod128 x hj]

theorem VSat.lane {c : Ctx} {v : V} {x : Nat} (h : VSat c v x) (j : Nat) (hj : j < 4) {t : T}
    (ht : v.get j = t) (hn : t ≠ .junk) : elem x 32 j = val c t := by
  have := h j hj; rw [ht] at this; exact this.eq hn

/-! ## Rules -/

theorem addT_sound (c : Ctx) (x y : T) (n1 n2 : Nat) (h1 : TSat c x n1) (h2 : TSat c y n2) :
    TSat c (addT x y) ((n1 + n2) % 2 ^ 32) := by
  cases x <;> cases y <;> simp only [addT] <;> try exact Or.inl rfl
  case lit.w k i =>
    split
    · rename_i h; right
      rw [h1.eq (by simp), h2.eq (by simp), h.2]; simp [val, BitVec.toNat_add]
    · exact Or.inl rfl
  case w.lit i k =>
    split
    · rename_i h; right
      rw [h1.eq (by simp), h2.eq (by simp), h.2]; simp [val, BitVec.toNat_add, Nat.add_comm]
    · exact Or.inl rfl
  case m1.w i j =>
    split
    · rename_i h; subst h; right
      rw [h1.eq (by simp), h2.eq (by simp)]; simp [val, BitVec.toNat_add]
    · exact Or.inl rfl
  case w.m1 j i =>
    split
    · rename_i h; subst h; right
      rw [h1.eq (by simp), h2.eq (by simp)]; simp [val, BitVec.toNat_add, Nat.add_comm]
    · exact Or.inl rfl
  case a.a i j =>
    split
    · rename_i h; obtain ⟨-, h⟩ := h; subst h; right
      rw [h1.eq (by simp), h2.eq (by simp)]; simp [val, BitVec.toNat_add]
    · split
      · rename_i h; obtain ⟨-, h⟩ := h; subst h; right
        rw [h1.eq (by simp), h2.eq (by simp)]; simp [val, BitVec.toNat_add, Nat.add_comm]
      · exact Or.inl rfl
  case e.e i j =>
    split
    · rename_i h; obtain ⟨-, h⟩ := h; subst h; right
      rw [h1.eq (by simp), h2.eq (by simp)]; simp [val, BitVec.toNat_add]
    · split
      · rename_i h; obtain ⟨-, h⟩ := h; subst h; right
        rw [h1.eq (by simp), h2.eq (by simp)]; simp [val, BitVec.toNat_add, Nat.add_comm]
      · exact Or.inl rfl

theorem VSat_add {c : Ctx} {u v : V} {x y : Nat} (hx : VSat c u x) (hy : VSat c v y) :
    VSat c (V.zip addT u v) (ExecSSE.pintOp (.add 32) x y) := by
  intro j hj
  rw [elem_pintOp_add _ _ (by omega)]
  have := addT_sound c _ _ _ _ (hx j hj) (hy j hj)
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ => exact this

theorem bswT_sound {c : Ctx} (hw : WF c) (t : T) (n : Nat) (h : TSat c t n) :
    TSat c (bswT t) (bswap32 n) := by
  cases t <;> simp only [bswT] <;> try exact Or.inl rfl
  case raw i =>
    split
    · rename_i hi; right
      rw [h.eq (by simp)]
      simp only [val]
      rw [hw.blkv i hi, sch_lt16 _ hi]
    · exact Or.inl rfl

theorem VSat_shuf {c : Ctx} {v : V} {x : Nat} (h : VSat c v x) (imm : Nat) :
    VSat c (shufV v imm) (pshufdNat x imm) := by
  apply VSat_ofFn
  intro j hj
  rw [elem_pshufd _ _ hj]
  exact h _ (Nat.mod_lt _ (by decide))

theorem VSat_align {c : Ctx} {u v : V} {x y : Nat} (hx : VSat c u x) (hy : VSat c v y)
    (hy128 : y < 2 ^ 128) {imm : Nat} (h4 : imm % 4 = 0) (h16 : imm < 16) :
    VSat c (alignV u v imm) (ExecSSE.pimmOp .palignr x y imm) := by
  apply VSat_ofFn
  intro j hj
  rw [elem_palignr _ _ _ _ hy128 h4 h16 hj]
  split
  · exact hy _ (by omega)
  · exact hx _ (by omega)

theorem VSat_blend {c : Ctx} {u v : V} {x y : Nat} (hx : VSat c u x) (hy : VSat c v y) :
    VSat c ⟨u.l0, u.l1, v.l2, v.l3⟩ (ExecSSE.pimmOp .pblendw x y 240) := by
  apply VSat_mk
  · rw [elem_pblendw240 _ _ _ (by decide)]; exact hx 0 (by decide)
  · rw [elem_pblendw240 _ _ _ (by decide)]; exact hx 1 (by decide)
  · rw [elem_pblendw240 _ _ _ (by decide)]; exact hy 2 (by decide)
  · rw [elem_pblendw240 _ _ _ (by decide)]; exact hy 3 (by decide)

theorem VSat_rnds2 {c : Ctx} {u v k : V} {x y z : Nat} (hx : VSat c u x) (hy : VSat c v y)
    (hz : VSat c k z) : VSat c (rnds2V u v k) (sha256rnds2 x y z) := by
  unfold rnds2V
  split
  · rename_i t ht
    split
    · rename_i h
      obtain ⟨hu, hv, hk0, hk1⟩ := h
      subst hu hv
      have a0 : elem x 32 0 = (eV c.st c.blk t).toNat := hx.lane 0 (by decide) (t := .e t) rfl T.noConfusion
      have a1 : elem x 32 1 = (eV c.st c.blk (t + 1)).toNat := hx.lane 1 (by decide) (t := .e (t + 1)) rfl T.noConfusion
      have a2 : elem x 32 2 = (aV c.st c.blk t).toNat := hx.lane 2 (by decide) (t := .a t) rfl T.noConfusion
      have a3 : elem x 32 3 = (aV c.st c.blk (t + 1)).toNat := hx.lane 3 (by decide) (t := .a (t + 1)) rfl T.noConfusion
      have b0 : elem y 32 0 = (eV c.st c.blk (t + 2)).toNat := hy.lane 0 (by decide) (t := .e (t + 2)) rfl T.noConfusion
      have b1 : elem y 32 1 = (eV c.st c.blk (t + 3)).toNat := hy.lane 1 (by decide) (t := .e (t + 3)) rfl T.noConfusion
      have b2 : elem y 32 2 = (aV c.st c.blk (t + 2)).toNat := hy.lane 2 (by decide) (t := .a (t + 2)) rfl T.noConfusion
      have b3 : elem y 32 3 = (aV c.st c.blk (t + 3)).toNat := hy.lane 3 (by decide) (t := .a (t + 3)) rfl T.noConfusion
      have k0 : elem z 32 0 = (K[t]! + (schedule c.blk)[t]!).toNat := hz.lane 0 (by decide) (t := .wk t) hk0 T.noConfusion
      have k1 : elem z 32 1 = (K[t + 1]! + (schedule c.blk)[t + 1]!).toNat := hz.lane 1 (by decide) (t := .wk (t + 1)) hk1 T.noConfusion
      obtain ⟨o0, o1, o2, o3⟩ := rnds2_spec c.st c.blk t x y z a0 a1 a2 a3 b0 b1 b2 b3 k0 k1
      exact VSat_mk (Or.inr o0) (Or.inr o1) (Or.inr o2) (Or.inr o3)
    · exact VSat_junk _ _
  · exact VSat_junk _ _

theorem VSat_msg1 {c : Ctx} {u v : V} {x y : Nat} (hx : VSat c u x) (hy : VSat c v y) :
    VSat c (msg1V u v) (sha256msg1 x y) := by
  unfold msg1V
  split
  · rename_i i hi
    split
    · rename_i h
      obtain ⟨hu, hv⟩ := h
      subst hu
      have ha : ∀ j, j < 4 → elem x 32 j = ((schedule c.blk)[i + j]!).toNat := by
        intro j hj
        match j, hj with
        | 0, _ => exact hx.lane 0 (by decide) (t := .w i) rfl T.noConfusion
        | 1, _ => exact hx.lane 1 (by decide) (t := .w (i + 1)) rfl T.noConfusion
        | 2, _ => exact hx.lane 2 (by decide) (t := .w (i + 2)) rfl T.noConfusion
        | 3, _ => exact hx.lane 3 (by decide) (t := .w (i + 3)) rfl T.noConfusion
      have hb : elem y 32 0 = ((schedule c.blk)[i + 4]!).toNat := hy.lane 0 (by decide) (t := .w (i + 4)) hv T.noConfusion
      apply VSat_mk
      · exact Or.inr (msg1_spec c.blk i x y 0 (by decide) ha hb)
      · exact Or.inr (msg1_spec c.blk i x y 1 (by decide) ha hb)
      · exact Or.inr (msg1_spec c.blk i x y 2 (by decide) ha hb)
      · exact Or.inr (msg1_spec c.blk i x y 3 (by decide) ha hb)
    · exact VSat_junk _ _
  · exact VSat_junk _ _

theorem VSat_msg2 {c : Ctx} {u v : V} {x y : Nat} (hx : VSat c u x) (hy : VSat c v y) :
    VSat c (msg2V u v) (sha256msg2 x y) := by
  unfold msg2V
  split
  · rename_i i hi
    split
    · rename_i h
      obtain ⟨hu, hv2, hv3, hlt⟩ := h
      subst hu
      have ha : ∀ j, j < 4 → elem x 32 j = ((schedule c.blk)[i + j]! +
          ssig0 (schedule c.blk)[i + j + 1]! + (schedule c.blk)[i + j + 9]!).toNat := by
        intro j hj
        match j, hj with
        | 0, _ => exact hx.lane 0 (by decide) (t := .m1p i) rfl T.noConfusion
        | 1, _ => exact hx.lane 1 (by decide) (t := .m1p (i + 1)) rfl T.noConfusion
        | 2, _ => exact hx.lane 2 (by decide) (t := .m1p (i + 2)) rfl T.noConfusion
        | 3, _ => exact hx.lane 3 (by decide) (t := .m1p (i + 3)) rfl T.noConfusion
      have h2 := msg2_spec c.blk i x y hlt ha
        (hy.lane 2 (by decide) (t := .w (i + 14)) hv2 T.noConfusion)
        (hy.lane 3 (by decide) (t := .w (i + 15)) hv3 T.noConfusion)
      apply VSat_mk
      · exact Or.inr (h2 0 (by decide))
      · exact Or.inr (h2 1 (by decide))
      · exact Or.inr (h2 2 (by decide))
      · exact Or.inr (h2 3 (by decide))
    · exact VSat_junk _ _
  · exact VSat_junk _ _


theorem VSat_mask {c : Ctx} {v : Nat} (h : VSat c maskV v) (hv : v < 2 ^ 128) : v = bswapMask := by
  have e0 := VSat.lane h 0 (by decide) (t := .lit 0x00010203) rfl T.noConfusion
  have e1 := VSat.lane h 1 (by decide) (t := .lit 0x04050607) rfl T.noConfusion
  have e2 := VSat.lane h 2 (by decide) (t := .lit 0x08090a0b) rfl T.noConfusion
  have e3 := VSat.lane h 3 (by decide) (t := .lit 0x0c0d0e0f) rfl T.noConfusion
  simp only [val] at e0 e1 e2 e3
  rw [lanes4 v hv, e0, e1, e2, e3]; rfl

theorem VSat_pshufb {c : Ctx} (hw : WF c) {u : V} {x v : Nat} (hx : VSat c u x) (hv : v = bswapMask) :
    VSat c (u.map bswT) (pshufbGo (x % 2 ^ 128) 16 v) := by
  subst hv
  intro j hj
  rw [pshufb_mask _ _ hj, elem_mod128 _ hj]
  have := bswT_sound hw _ _ (hx j hj)
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ => exact this

/-! ## State-level facts -/

theorem Rep.rip {c : Ctx} {A : Abs} {s : Janus.Amd64.State} (hr : Rep c A s) (r : Janus.Amd64.W64) :
    Rep c A { s with rip := r } := ⟨hr.regs, hr.xmm, hr.d0, hr.d1, hr.out, hr.regions⟩

theorem Rep.setX {c : Ctx} {A : Abs} {s : Janus.Amd64.State} (hr : Rep c A s) (d : Nat) {v : V}
    (w : W128) (hv : VSat c v w.toNat) :
    Rep c { A with x := updX A.x d v } (s.setXmm d w) := by
  refine ⟨hr.regs, fun n => ?_, hr.d0, hr.d1, hr.out, hr.regions⟩
  simp only [State.setXmm, updX]
  split
  · exact hv
  · exact hr.xmm n

theorem VSat_ofNat {c : Ctx} {v : V} {x : Nat} (h : VSat c v x) :
    VSat c v (BitVec.ofNat 128 x).toNat := h.congr fun j hj => elem_ofNat128 x hj

theorem VSat_mod {c : Ctx} {v : V} {x : Nat} (h : VSat c v x) :
    VSat c v (x % 2 ^ (8 * 16)) := h.congr fun j hj => elem_mod128 x hj

/-! ## Cells -/

def Cell.addr (c : Ctx) : Cell → Nat
  | .dst k => c.D + 16 * k
  | .blk q => c.B + 16 * q
  | .rod o => rodataBase + o

def Cell.ok : Cell → Prop
  | .dst k => k < 2
  | .blk q => q < 4
  | .rod o => o + 16 ≤ 272 ∧ o % 16 = 0

theorem ea_base (s : Janus.Amd64.State) (next : Janus.Amd64.W64) (r sc d : Nat) :
    (ea s next ⟨some r, none, sc, d, false, false⟩).toNat = ((s.regs r).toNat + d) % 2 ^ 64 := by
  simp [ea, eaOff]

theorem ea_rip (s : Janus.Amd64.State) (next : Janus.Amd64.W64) (b i : Option Nat) (sc d : Nat) :
    (ea s next ⟨b, i, sc, d, true, false⟩).toNat = (next.toNat + d) % 2 ^ 64 := by
  simp [ea, eaOff]

theorem WF.bD {c : Ctx} (hw : WF c) : c.D + 32 ≤ 2 ^ 48 := accessible_bound _ hw.acD
theorem WF.bB {c : Ctx} (hw : WF c) : c.B + 64 ≤ 2 ^ 48 := accessible_bound _ hw.acB

theorem cellOf_spec {c : Ctx} {A : Abs} {s : Janus.Amd64.State} {pc len : Nat} {a : Addr}
    {cl : Cell} (next : Janus.Amd64.W64) (hn : next.toNat = (base + pc + len) % 2 ^ 64) (hw : WF c) (hr : Rep c A s)
    (h : cellOf pc len a = some cl) : (ea s next a).toNat = cl.addr c ∧ cl.ok := by
  have hD := hw.bD
  have hB := hw.bB
  obtain ⟨bs, index, scale, disp, rip, fs⟩ := a
  unfold cellOf at h
  split at h
  · rename_i hc
    obtain ⟨hfs, hidx⟩ := hc
    simp only at hfs hidx
    subst hfs hidx
    cases rip with
    | true =>
      simp only [ite_true] at h
      split at h
      · rename_i hc
        cases h
        rw [ea_rip, hn]
        simp only [Cell.addr, Cell.ok]
        unfold rodataBase at *
        omega
      · cases h
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      cases bs with
      | none => cases h
      | some r =>
        simp only at h
        rw [ea_base, hr.regs]
        split at h
        · subst r
          rw [hw.rdi, BitVec.toNat_ofNat]
          split at h
          · cases h; subst disp; simp only [Cell.addr, Cell.ok]; omega
          · split at h
            · cases h; subst disp; simp only [Cell.addr, Cell.ok]; omega
            · cases h
        · split at h
          · subst r
            rw [hw.rsi, BitVec.toNat_ofNat]
            split at h
            · rename_i hq
              cases h; simp only [Cell.addr, Cell.ok]; omega
            · cases h
          · cases h
  · cases h

theorem readLE_rdL {m : Janus.Arm64.Memory} {l : List Nat} {b : Nat} : ∀ n o,
    (∀ i, o ≤ i → i < o + n → (m.bytes (b + i)).toNat = l.getD i 0) → m.readLE (b + o) n = rdL l o n
  | 0, o, _ => rfl
  | n + 1, o, h => by
    rw [readLE_succ, rdL, h o (Nat.le_refl _) (by omega), show b + o + 1 = b + (o + 1) by omega,
      readLE_rdL n (o + 1) (fun i h1 h2 => h i (by omega) (by omega))]

theorem Rep.read {c : Ctx} {A : Abs} {s : Janus.Amd64.State} {cl : Cell} (hw : WF c)
    (hr : Rep c A s) (hok : cl.ok) :
    s.mem.accessible (cl.addr c) 16 false = true ∧
    VSat c (readCell A cl) (s.mem.readLE (cl.addr c) 16) := by
  have hD := hw.bD
  have hB := hw.bB
  rw [accessible_congr hr.regions]
  cases cl with
  | dst k =>
    simp only [Cell.ok] at hok
    refine ⟨accessible_weaken _ (accessible_mono _ hw.acD (by simp [Cell.addr]) (by simp [Cell.addr]; omega)), ?_⟩
    simp only [readCell, Cell.addr]
    match k, hok with
    | 0, _ => simpa using hr.d0
    | 1, _ => simpa using hr.d1
  | blk q =>
    simp only [Cell.ok] at hok
    refine ⟨accessible_mono _ hw.acB (by simp [Cell.addr]) (by simp [Cell.addr]; omega), ?_⟩
    simp only [readCell, Cell.addr]
    apply VSat_ofFn
    intro j hj
    right
    rw [elem_readLE_32 _ (by omega)]
    simp only [val]
    rw [show c.B + 16 * q + 4 * j = c.B + 4 * (4 * q + j) by omega]
    apply readLE_congr
    intro i hi
    apply hr.out
    have := hw.disj
    omega
  | rod o =>
    simp only [Cell.ok] at hok
    refine ⟨accessible_mono _ hw.acR (by simp [Cell.addr]) (by simp [Cell.addr]; omega), ?_⟩
    simp only [readCell, Cell.addr]
    apply VSat_ofFn
    intro j hj
    right
    rw [elem_readLE_32 _ (by omega)]
    simp only [val]
    rw [show rodataBase + o + 4 * j = rodataBase + (o + 4 * j) by omega]
    rw [← readLE_rdL 4 (o + 4 * j) (fun i h1 h2 => hw.rod i (by omega))]
    apply readLE_congr
    intro i hi
    apply hr.out
    have := hw.rdisj
    omega

theorem Rep.write0 {c : Ctx} {A : Abs} {s : Janus.Amd64.State} (hw : WF c) (hr : Rep c A s)
    (src : Nat) :
    s.mem.accessible c.D 16 true = true ∧
    Rep c { A with d0 := A.x src } { s with mem := s.mem.writeLE c.D 16 (s.xmm src).toNat } := by
  have hD := hw.bD
  rw [accessible_congr hr.regions]
  refine ⟨accessible_mono _ hw.acD (Nat.le_refl _) (by omega), hr.regs, hr.xmm, ?_, ?_,
    fun a ha => ?_, by simp [hr.regions]⟩
  · simp only
    rw [readLE_writeLE_self, show (256:Nat) ^ 16 = 2 ^ 128 by rfl]
    exact (hr.xmm src).congr fun j hj => elem_mod_two_pow (k := 128) (by omega)
  · simp only
    rw [readLE_writeLE_of_disjoint _ _ (by omega)]
    exact hr.d1
  · simp only
    rw [bytes_writeLE_outside _ (by omega)]
    exact hr.out a ha

theorem Rep.write1 {c : Ctx} {A : Abs} {s : Janus.Amd64.State} (hw : WF c) (hr : Rep c A s)
    (src : Nat) :
    s.mem.accessible (c.D + 16) 16 true = true ∧
    Rep c { A with d1 := A.x src } { s with mem := s.mem.writeLE (c.D + 16) 16 (s.xmm src).toNat } := by
  have hD := hw.bD
  rw [accessible_congr hr.regions]
  refine ⟨accessible_mono _ hw.acD (by omega) (by omega), hr.regs, hr.xmm, ?_, ?_,
    fun a ha => ?_, by simp [hr.regions]⟩
  · simp only
    rw [readLE_writeLE_of_disjoint _ _ (by omega)]
    exact hr.d0
  · simp only
    rw [readLE_writeLE_self, show (256:Nat) ^ 16 = 2 ^ 128 by rfl]
    exact (hr.xmm src).congr fun j hj => elem_mod_two_pow (k := 128) (by omega)
  · simp only
    rw [bytes_writeLE_outside _ (by omega)]
    exact hr.out a ha


/-! ## One instruction -/

theorem aexec_sound {c : Ctx} {A A' : Abs} {s : Janus.Amd64.State} {op : Op} {pc len : Nat}
    (hw : WF c) (hr : Rep c A s) (hn : (s.rip.toNat + len) % 2 ^ 64 = (base + pc + len) % 2 ^ 64)
    (h : aexec pc len A op = some A') :
    ∃ s', exec op.toInstr len s = .ok s' ∧ Rep c A' s' ∧
      s'.rip = BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) := by
  have hnx : (BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)).toNat = (base + pc + len) % 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_mod, hn]
  cases op with
  | ld al d a =>
    simp only [aexec] at h
    split at h
    · rename_i cl hcl
      split at h
      · rename_i hal
        cases h
        obtain ⟨hea, hok⟩ := cellOf_spec _ hnx hw hr hcl
        obtain ⟨hacc, hv⟩ := hr.read hw hok
        have h16 : al = true → cl.addr c % 16 = 0 := by
          intro ht; subst ht
          cases cl with
          | rod o => simp only [Cell.ok] at hok; simp only [Cell.addr]; unfold rodataBase; omega
          | dst k => simp [Cell.alOk] at hal
          | blk q => simp [Cell.alOk] at hal
        cases al with
        | false =>
          simp only [Op.toInstr, Janus.Amd64.exec, readX, writeX, hea, Janus.Amd64.load, hacc, Bool.false_eq_true,
            false_and, ite_false, ite_true]
          exact ⟨_, rfl, (hr.setX d _ (VSat_ofNat hv)).rip _, rfl⟩
        | true =>
          simp only [Op.toInstr, Janus.Amd64.exec, readX, writeX, hea, Janus.Amd64.load, hacc, h16 rfl, ne_eq,
            not_true_eq_false, and_false, ite_false, ite_true]
          exact ⟨_, rfl, (hr.setX d _ (VSat_ofNat hv)).rip _, rfl⟩
      · cases h
    · cases h
  | st al a src =>
    simp only [aexec] at h
    split at h
    · rename_i k hcl
      obtain ⟨hea, hok⟩ := cellOf_spec _ hnx hw hr hcl
      simp only [Cell.ok] at hok
      split at h
      · rename_i hal
        subst hal
        split at h
        · rename_i hk
          subst hk
          cases h
          obtain ⟨hacc, hr'⟩ := hr.write0 hw src
          simp only [Cell.addr, Nat.mul_zero, Nat.add_zero] at hea
          simp only [Op.toInstr, Janus.Amd64.exec, readX, writeX, hea, Janus.Amd64.store, hacc, accessible_weaken _ hacc,
            Bool.false_eq_true, false_and, ite_false, ite_true]
          exact ⟨_, rfl, hr'.rip _, rfl⟩
        · rename_i hk
          have hk1 : k = 1 := by omega
          subst hk1
          cases h
          obtain ⟨hacc, hr'⟩ := hr.write1 hw src
          simp only [Cell.addr, Nat.mul_one] at hea
          simp only [Op.toInstr, Janus.Amd64.exec, readX, writeX, hea, Janus.Amd64.store, hacc, accessible_weaken _ hacc,
            Bool.false_eq_true, false_and, ite_false, ite_true]
          exact ⟨_, rfl, hr'.rip _, rfl⟩
      · cases h
    · cases h
  | mov al d src =>
    simp only [aexec, Option.some.injEq] at h
    subst h
    simp only [Op.toInstr, Janus.Amd64.exec, readX, writeX]
    exact ⟨_, rfl, (hr.setX d _ (hr.xmm src)).rip _, rfl⟩
  | pshufd d src imm =>
    simp only [aexec, Option.some.injEq] at h
    subst h
    simp only [Op.toInstr, Janus.Amd64.exec, readX]
    exact ⟨_, rfl, (hr.setX d _ (VSat_ofNat (VSat_shuf (hr.xmm src) imm))).rip _, rfl⟩
  | pshufb d src =>
    simp only [aexec] at h
    split at h
    · rename_i hm
      cases h
      have hmask : (s.xmm src).toNat = bswapMask :=
        VSat_mask (hm ▸ hr.xmm src) (BitVec.isLt _)
      simp only [Op.toInstr, Janus.Amd64.exec, readX]
      refine ⟨_, rfl, (hr.setX d _ ?_).rip _, rfl⟩
      simp only [sseBin, vecBin, Nat.reduceDiv, pshufbLanes, Nat.mul_zero, Nat.add_zero]
      apply VSat_ofNat
      rw [hmask, show bswapMask % 2 ^ 128 = bswapMask by rfl]
      exact VSat_pshufb hw (hr.xmm d) rfl
    · cases h
  | padd d src =>
    simp only [aexec, Option.some.injEq] at h
    subst h
    simp only [Op.toInstr, Janus.Amd64.exec, ExecSSE.exec, ExecSSE.readN, ExecSSE.doneX]
    exact ⟨_, rfl, (hr.setX d _ (VSat_ofNat (VSat_add (hr.xmm d) (VSat_mod (hr.xmm src))))).rip _, rfl⟩
  | paddM d a =>
    simp only [aexec] at h
    split at h
    · rename_i o hcl
      cases h
      obtain ⟨hea, hok⟩ := cellOf_spec _ hnx hw hr hcl
      obtain ⟨hacc, hv⟩ := hr.read hw hok
      have h16 : (Cell.rod o).addr c % 16 = 0 := by
        simp only [Cell.ok] at hok; simp only [Cell.addr]; unfold rodataBase; omega
      simp only [Op.toInstr, Janus.Amd64.exec, ExecSSE.exec, ExecSSE.readN, ExecSSE.doneX, eaNat, hea, h16,
        Janus.Amd64.load, hacc, ne_eq, not_true_eq_false, and_false, ite_false, ite_true]
      exact ⟨_, rfl, (hr.setX d _ (VSat_ofNat (VSat_add (hr.xmm d) hv))).rip _, rfl⟩
    · cases h
  | pblendw d src imm =>
    simp only [aexec] at h
    split at h
    · rename_i him
      subst him
      cases h
      simp only [Op.toInstr, Janus.Amd64.exec, ExecSSE.exec, ExecSSE.readN, ExecSSE.doneX]
      exact ⟨_, rfl, (hr.setX d _ (VSat_ofNat (VSat_blend (hr.xmm d) (VSat_mod (hr.xmm src))))).rip _, rfl⟩
    · cases h
  | palignr d src imm =>
    simp only [aexec] at h
    split at h
    · rename_i him
      cases h
      simp only [Op.toInstr, Janus.Amd64.exec, ExecSSE.exec, ExecSSE.readN, ExecSSE.doneX]
      exact ⟨_, rfl, (hr.setX d _ (VSat_ofNat (VSat_align (hr.xmm d) (VSat_mod (hr.xmm src))
        (Nat.mod_lt _ (by decide)) him.1 him.2))).rip _, rfl⟩
    · cases h
  | sha o d src =>
    cases o <;> simp only [aexec, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      simp only [Op.toInstr, Janus.Amd64.exec, ExecCrypto.exec, ExecSSE.readN, ExecSSE.doneX, shaOp]
    · exact ⟨_, rfl, (hr.setX d _ (VSat_ofNat (VSat_rnds2 (hr.xmm d) (VSat_mod (hr.xmm src))
        (hr.xmm 0)))).rip _, rfl⟩
    · exact ⟨_, rfl, (hr.setX d _ (VSat_ofNat (VSat_msg1 (hr.xmm d) (VSat_mod (hr.xmm src))))).rip _, rfl⟩
    · exact ⟨_, rfl, (hr.setX d _ (VSat_ofNat (VSat_msg2 (hr.xmm d) (VSat_mod (hr.xmm src))))).rip _, rfl⟩


/-! ## Runs -/

set_option maxRecDepth 20000 in
theorem code_length : code.length = codeLen := by rfl

/-- A return address outside the function's code. -/
def OutCode (ret : Nat) : Prop := ret < base ∨ base + codeLen ≤ ret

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

theorem runA_sound {c : Ctx} {stop ret : Nat} (hw : WF c) (hret : OutCode ret) :
    ∀ fuel pc A A' s, runA stop fuel pc A = some A' → Rep c A s →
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
          · rename_i op hop
            split at h
            · rename_i heq
              split at h
              · rename_i A1 hA1
                subst heq
                have hn : (s.rip.toNat + len) % 2 ^ 64 = (base + pc + len) % 2 ^ 64 := by
                  rw [hrip, rip_toNat hlt]
                obtain ⟨s1, hex, hr1, hrip1⟩ := aexec_sound hw hr hn hA1
                have hst : Janus.Amd64.step (window pc) s = .ok s1 := by
                  rw [step_of_decode hdec]; exact hex
                have hrip1' : s1.rip = BitVec.ofNat 64 (base + (pc + len)) := by
                  rw [hrip1, hn]
                  apply BitVec.eq_of_toNat_eq
                  simp only [BitVec.toNat_ofNat, Nat.mod_mod, Nat.add_assoc]
                obtain ⟨k, s', hs, hr', hrip'⟩ := ih (pc + len) A1 A' s1 h hr1 hrip1'
                refine ⟨k + 1, s', .step ?_ (stubAt_none ret _) ?_ hst hs, hr', hrip'⟩
                · rw [hrip, rip_toNat hlt, Program.exitAddr_withExit]; unfold OutCode at hret; omega
                · rw [hrip, rip_toNat hlt]; exact fetch_at ret pc hlt
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h

end Sha256X86
