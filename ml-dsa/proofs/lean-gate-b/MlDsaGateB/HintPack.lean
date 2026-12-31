import MlDsaExtractGateB.Hints
import MlDsaGateB.Codec

/-!
Refinement of both loops of the three extracted Hint::bit_pack instances.
The invariant is stated in terms of the specification's lists of positions and
cumulative row lengths, and includes the padding and the unwritten suffix.
-/

namespace MlDsaGateB.HintPack

open Aeneas Aeneas.Std Result ControlFlow ml_dsa_extract_gate_b ml_dsa.hint
open Spec.Fips204 MlDsaGateB.Codec

private theorem of_wp {α : Type} {e : Result α} {P : α → Prop}
    (h : WP.spec e P) : ∃ x, e = ok x ∧ P x := by
  cases e with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis ev k => exact False.elim ((WP.spec_vis ev k).mp h)
  | div => exact False.elim (WP.spec_div.mp h)

private theorem next (j : Usize) (hj : j.val < 256) :
    ∃ k : Usize, k.val = j.val + 1 ∧
      Mono.range_next_usize ⟨j, 256#usize⟩ = ok (some j, ⟨k, 256#usize⟩) := by
  obtain ⟨k, hk, hv⟩ := of_wp (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
  have h : j < 256#usize := hj
  refine ⟨k, hv, ?_⟩
  simp only [Mono.range_next_usize, h, ↓reduceIte, hk, bind_ok]

private theorem seq {α β : Type} {m : Result α} {v : α} {f : α → Result β} {r : Result β}
    (h : m = ok v) (k : f v = r) : Aeneas.Std.bind m f = r := by
  rw [h, bind_ok]; exact k

private theorem next8 (j n : U8) (hj : j.val < n.val) :
    ∃ k : U8, k.val = j.val + 1 ∧
      Mono.range_next_u8 ⟨j, n⟩ = ok (some j, ⟨k, n⟩) := by
  obtain ⟨k, hk, hv⟩ := of_wp (U8.add_spec (x := j) (y := 1#u8) (by scalar_tac))
  have h : j < n := hj
  refine ⟨k, hv, ?_⟩
  simp only [Mono.range_next_u8, h, ↓reduceIte, hk, bind_ok]

private theorem into_idx (j : U8) :
    ∃ i : Usize, Mono.into j = ok i ∧ i.val = j.val := by
  refine ⟨UScalar.cast .Usize j, rfl, ?_⟩
  simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by change j.val < 2 ^ System.Platform.numBits; scalar_tac)


/-- Convert the fixed-size Rust matrix to the specification's representation. -/
def rows {n : Usize} (a : Array (Array Bool 256#usize) n) : _root_.Array (_root_.Array Bool) :=
  (a.val.map (fun r => r.val.toArray)).toArray

private theorem read_cell {n : Usize} (a : Array (Array Bool 256#usize) n)
    (i j : Usize) (hi : i.val < n.val) (hj : j.val < 256) :
    ∃ r, Mono.ha_index_usize a i = ok r ∧ Mono.ha_index_usize r j = ok ((rows a)[i.val]!)[j.val]! := by
  obtain ⟨r, hr, vr⟩ := of_wp (Array.index_usize_spec a i (by simpa using hi))
  obtain ⟨b, hb, vb⟩ := of_wp (Array.index_usize_spec r j (by simpa using hj))
  refine ⟨r, hr, ?_⟩
  have he : (rows a)[i.val]! = r.val.toArray := by
    rw [getElem!_pos _ _ (by simpa [rows] using hi)]
    simp only [rows, List.getElem_toArray, List.getElem_map, vr]
  rw [he, getElem!_pos _ _ (by simpa using hj), List.getElem_toArray, ← vb]
  exact hb

private theorem weight {n : Usize} (a : Array (Array Bool 256#usize) n) :
    hintWeight (rows a) = (hintPos (rows a) n.val).length := by
  apply hintWeight_eq _ _ (by simp [rows])
  intro i hi
  rw [getElem!_pos _ _ (by simpa [rows] using hi)]
  simp [rows]

private theorem write_at {n : Usize} (y : Array U8 n) (k : Usize) (hk : k.val < n.val) :
    ∃ old, Mono.ha_index_mut_usize y k = ok (old, Std.Array.set y k) := by
  obtain ⟨old, he, _⟩ := of_wp (Array.index_usize_spec y k (by simpa using hk))
  exact ⟨old, by simp only [Mono.ha_index_mut_usize, Array.index_mut_usize, Bind.bind, he, bind_ok]⟩

private theorem as_byte (i : Usize) (hi : i.val < 256) :
    ∃ b, U8.Insts.Module_latticeTruncateTruncateUsize.truncate i = ok b ∧ b.val = i.val := by
  simp only [U8.Insts.Module_latticeTruncateTruncateUsize.truncate, lift, bind_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth]
  change (i.val &&& (core.convert.num.FromUsizeU8.from core.num.U8.MAX).val) % 256 = i.val
  rw [core.convert.num.FromUsizeU8.from_val_eq]
  change (i.val &&& (2 ^ 8 - 1)) % 256 = i.val
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi]

private abbrev Matrix := _root_.Array (_root_.Array Bool)
private abbrev bytes {n : Usize} (y : Array U8 n) := y.val.map fun x => UInt8.ofNat x.val

private def cuts (h : Matrix) (i : Nat) :=
  ((List.range i).map fun r => (hintPos h (r+1)).length).map UInt8.ofNat

private def positions (h : Matrix) (i j : Nat) :=
  hintPos h i ++ ((List.range j).filter fun c => (h[i]!)[c]!)

private theorem pos_stop (h : Matrix) (i : Nat) :
    positions h i 256 = hintPos h (i+1) := (hintPos_succ h i).symm

private theorem pos_bound (h : Matrix) (i j : Nat) (hj : j ≤ 256) :
    (positions h i j).length ≤ (hintPos h (i+1)).length := by
  rw [← pos_stop, positions, positions, ← Nat.add_sub_of_le hj, List.range_add, List.filter_append]
  simp

private theorem pos_succ (h : Matrix) (i j : Nat) :
    positions h i (j+1) = positions h i j ++ (if (h[i]!)[j]! then [j] else []) := by
  simp only [positions, List.range_succ, List.filter_append, List.filter_cons,
    List.filter_nil, List.append_assoc]

private def Valid {n : Usize} (p : Params) (h : Matrix) (i : Nat) (xs : List Nat)
    (y : Array U8 n) (k : Usize) : Prop :=
  k.val = xs.length ∧
    bytes y = xs.map UInt8.ofNat ++ List.replicate (p.omega - xs.length) 0 ++
      (cuts h i ++ List.replicate (p.k - i) 0)

private theorem write_position {n : Usize} {p : Params} {h : Matrix} {i : Nat} {xs : List Nat}
    {y : Array U8 n} {k : Usize} (hv : Valid p h i xs y k)
    {b : U8} {j : Nat} (hb : b.val = j) {l : Usize} (hl : l.val = k.val + 1)
    (hlt : xs.length < p.omega) :
    Valid p h i (xs ++ [j]) (y.set k b) l := by
  obtain ⟨hk, hy⟩ := hv
  refine ⟨by simp [hl, hk], ?_⟩
  unfold bytes at hy ⊢
  rw [Array.set_val_eq, List.map_set, hy, hk, hb, List.set_append_left _ _ (by simp; omega),
    List.set_append_right _ _ (by simp), List.length_map, Nat.sub_self,
    show p.omega - xs.length = p.omega - (xs.length + 1) + 1 by omega, List.replicate_succ]
  simp

private theorem write_cut {n : Usize} {p : Params} {h : Matrix} {i : Nat}
    {y : Array U8 n} {k : Usize} (hv : Valid p h i (hintPos h (i+1)) y k)
    {b : U8} (hb : b.val = k.val) {a : Usize} (ha : a.val = p.omega + i)
    (hle : (hintPos h (i+1)).length ≤ p.omega) (hi : i < p.k) :
    Valid p h (i+1) (hintPos h (i+1)) (y.set a b) k := by
  obtain ⟨hk, hy⟩ := hv
  refine ⟨hk, ?_⟩
  unfold bytes at hy ⊢
  rw [Array.set_val_eq, List.map_set, hy, ha, hb, hk, List.set_append_right _ _ (by simp; omega)]
  have cutlen : (cuts h i).length = i := by simp [cuts]
  have prefixlen : ((hintPos h (i+1)).map UInt8.ofNat ++
      List.replicate (p.omega - (hintPos h (i+1)).length) (0 : UInt8)).length = p.omega := by
    simp; omega
  rw [prefixlen, Nat.add_sub_cancel_left, List.set_append_right _ _ (by omega), cutlen,
    Nat.sub_self, show p.k - i = p.k - (i + 1) + 1 by omega, List.replicate_succ]
  simp [cuts, List.range_succ]


private abbrev State (α S : Type) (n : Usize) :=
  core.ops.range.Range α × S × Array U8 n × Usize

/-- Induction over a generated range loop. The output shape differs between the two loops. -/
private theorem run {ty : UScalarTy} {S T : Type} {n : Usize}
    (limit : UScalar ty) (self : S) (finish : Array U8 n → Usize → T)
    (inv : Nat → Array U8 n → Usize → Prop)
    {body : State (UScalar ty) S n → Result (ControlFlow (State (UScalar ty) S n) T)}
    {start : UScalar ty} {init : Array U8 n} {count : Usize}
    (hz : start.val = 0) (hv : inv 0 init count)
    (stop : ∀ (j : UScalar ty) y k, j.val = limit.val →
      body (⟨j, limit⟩, self, y, k) = ok (done (finish y k)))
    (step : ∀ (j : UScalar ty) y k, j.val < limit.val → inv j.val y k →
      ∃ (l : UScalar ty), ∃ z c, l.val = j.val + 1 ∧ inv l.val z c ∧
        body (⟨j, limit⟩, self, y, k) = ok (cont (⟨l, limit⟩, self, z, c))) :
    ∃ z c, inv limit.val z c ∧
      loop body (⟨start, limit⟩, self, init, count) = ok (finish z c) := by
  suffices ∀ (rem : Nat) (j : UScalar ty) y k, j.val + rem = limit.val → inv j.val y k →
      ∃ z c, inv limit.val z c ∧ loop body (⟨j, limit⟩, self, y, k) = ok (finish z c) from
    this limit.val start init count (by omega) (by rwa [hz])
  intro rem
  induction rem with
  | zero =>
    intro j y k hj hi
    have h : j.val = limit.val := by omega
    refine ⟨y, k, h ▸ hi, ?_⟩
    rw [loop, stop j y k h, bind_ok]
  | succ rem ih =>
    intro j y k hj hi
    obtain ⟨l, z, c, hl, hv', he⟩ := step j y k (by omega) hi
    obtain ⟨z', c', hz', he'⟩ := ih l z c (by omega) hv'
    refine ⟨z', c', hz', ?_⟩
    rw [loop, he, bind_ok]
    exact he'

private def Scan {S : Type} {n : Usize} (p : Params) (h : Matrix) (self : S)
    (scan : core.ops.range.Range Usize → S → Array U8 n → Usize → Usize →
      Result (S × Array U8 n × Usize)) : Prop :=
  ∀ (i : Usize) y k, i.val < p.k → (hintPos h (i.val+1)).length ≤ p.omega →
    Valid p h i.val (hintPos h i.val) y k →
    ∃ z c, Valid p h i.val (hintPos h (i.val+1)) z c ∧
      scan ⟨0#usize, 256#usize⟩ self y k i = ok (self, z, c)

-- These tactics only discharge the step obligations for concrete generated bodies.
-- They introduce no new encoder definitions.
local macro "scan_proof " p:ident " with " fn:ident " and " body:ident " and " deref:ident : tactic =>
  `(tactic| (
    intro a i y k hi hw hv
    have bound : ($p).omega < 256 := by decide
    have stop := pos_stop (rows a) i.val
    rw [← stop]
    unfold $fn
    refine run 256#usize _ (fun z c => (_, z, c))
      (fun j => Valid $p (rows a) i.val (positions (rows a) i.val j)) rfl ?_ ?_ ?_
    · simpa only [positions, List.range_zero, List.filter_nil, List.append_nil] using hv
    · intro j z c hj
      change j.val = 256 at hj
      have hn : ¬j < 256#usize := by change ¬j.val < 256; omega
      unfold $body
      simp [Mono.range_next_usize, hn]
    · intro j z c hj hv'
      obtain ⟨l, hl, hnext⟩ := next j hj
      obtain ⟨r, hr, hb⟩ := read_cell a i j hi hj
      have hm := pos_bound (rows a) i.val (j.val+1) hj
      rw [pos_succ] at hm
      cases he : ((rows a)[i.val]!)[j.val]! with
      | false =>
        refine ⟨l, z, c, hl, ?_, ?_⟩
        · simpa only [hl, pos_succ, he, Bool.false_eq_true, ↓reduceIte, List.append_nil] using hv'
        · unfold $body
          apply seq hnext
          apply seq (show $deref ⟨a⟩ = ok a from rfl)
          apply seq hr
          apply seq hb
          simp only [he, Bool.false_eq_true, ↓reduceIte]
      | true =>
        simp only [he, ↓reduceIte, List.length_append, List.length_singleton] at hm
        have hlt : (positions (rows a) i.val j.val).length < ($p).omega := by omega
        have hc := hv'.1
        have size : ($p).omega < z.val.length := by rw [Array.property]; decide
        obtain ⟨b, hb', vb⟩ := as_byte j hj
        rw [Array.property] at size
        obtain ⟨_, hw'⟩ := write_at z c (by omega)
        obtain ⟨k', hk', vk'⟩ := of_wp (Usize.add_spec (x := c) (y := 1#usize) (by scalar_tac))
        refine ⟨l, z.set c b, k', hl, ?_, ?_⟩
        · simp only [hl, pos_succ, he, ↓reduceIte]
          exact write_position hv' vb vk' hlt
        · unfold $body
          apply seq hnext
          apply seq (show $deref ⟨a⟩ = ok a from rfl)
          apply seq hr
          apply seq hb
          simp only [he, ↓reduceIte]
          apply seq hb'
          apply seq hw'
          apply seq hk'
          rfl))

private theorem scan44 : ∀ a, Scan mlDsa44 (rows a) (⟨a⟩ : Hint) HintMlDsa44.bit_pack_loop0_loop0 := by
  scan_proof mlDsa44 with HintMlDsa44.bit_pack_loop0_loop0 and
    HintMlDsa44.bit_pack_loop0_loop0.body and
    module_lattice.maybe_box.MaybeBox_3.Insts.CoreOpsDerefDeref.deref


private theorem scan65 : ∀ a, Scan mlDsa65 (rows a) (⟨a⟩ : Hint_1) Hint_1MlDsa65.bit_pack_loop0_loop0 := by
  scan_proof mlDsa65 with Hint_1MlDsa65.bit_pack_loop0_loop0 and
    Hint_1MlDsa65.bit_pack_loop0_loop0.body and
    module_lattice.maybe_box.MaybeBox_4.Insts.CoreOpsDerefDeref.deref

private theorem scan87 : ∀ a, Scan mlDsa87 (rows a) (⟨a⟩ : Hint_2) Hint_2MlDsa87.bit_pack_loop0_loop0 := by
  scan_proof mlDsa87 with Hint_2MlDsa87.bit_pack_loop0_loop0 and
    Hint_2MlDsa87.bit_pack_loop0_loop0.body and
    module_lattice.maybe_box.MaybeBox_5.Insts.CoreOpsDerefDeref.deref

private theorem init_valid (p : Params) (h : Matrix) (n : Usize) (hn : n.val = p.omega + p.k) :
    Valid p h 0 (hintPos h 0) (Array.repeat n 0#u8) 0#usize := by
  refine ⟨rfl, ?_⟩
  rw [show hintPos h 0 = [] from rfl, show cuts h 0 = [] from rfl]
  unfold bytes
  rw [Array.repeat_val, List.map_replicate, hn, List.replicate_add]
  simp

private theorem final_valid {p : Params} {h : Matrix} {n : Usize} {y : Array U8 n} {k : Usize}
    (hv : Valid p h p.k (hintPos h p.k) y k) : bytes y = hintBitPack p h := by
  rw [hv.2, Nat.sub_self, List.replicate_zero, List.append_nil]
  rfl

private theorem run_outer {S : Type} {n : Usize} (p : Params) (h : Matrix)
    (self : S) (limit : U8) (hl : limit.val = p.k) (hn : n.val = p.omega + p.k)
    (hw : hintWeight h ≤ p.omega) (he : hintWeight h = (hintPos h p.k).length)
    {body : State U8 S n → Result (ControlFlow (State U8 S n) (Array U8 n))}
    (stop : ∀ (j : U8) y k, j.val = limit.val →
      body (⟨j, limit⟩, self, y, k) = ok (done y))
    (step : ∀ (j : U8) y k, j.val < limit.val →
      Valid p h j.val (hintPos h j.val) y k → (hintPos h (j.val+1)).length ≤ p.omega →
      ∃ (l : U8), ∃ z c, l.val = j.val + 1 ∧ Valid p h l.val (hintPos h l.val) z c ∧
        body (⟨j, limit⟩, self, y, k) = ok (cont (⟨l, limit⟩, self, z, c))) :
    ∃ z, loop body (⟨0#u8, limit⟩, self, Array.repeat n 0#u8, 0#usize) = ok z ∧
      bytes z = hintBitPack p h := by
  have hstep := fun j y k hj hv => step j y k hj hv
    (le_trans (hintPos_mono h (show j.val + 1 ≤ p.k by omega)) (by omega))
  obtain ⟨z, _, hv, hz⟩ := run limit self (fun y _ => y)
    (fun i => Valid p h i (hintPos h i)) (start := 0#u8) rfl (init_valid p h n hn) stop hstep
  rw [hl] at hv
  exact ⟨z, hz, final_valid hv⟩

local macro "pack_proof " p:ident " with " fn:ident " and " outer:ident " and " body:ident
    " using " scan:ident " offset " offset:term " at " k:ident " and " w:ident : tactic =>
  `(tactic| (
    intro a hw
    unfold $fn $k $w
    simp only [Mono.ha_default, Mono.MonoDefault.default, Mono.range_into_iter, bind_ok]
    unfold $outer
    refine run_outer $p (rows a) _ _ rfl rfl hw (weight a) ?_ ?_
    · intro j y k hj
      unfold $body
      have hn := Nat.not_lt.mpr (Nat.le_of_eq hj.symm)
      simp only [Mono.range_next_u8]
      split
      · exact False.elim (hn (by assumption))
      · rw [bind_ok]
        rfl
    · intro j y k hj hv hbound
      have hω : ($p).omega < 256 := by decide
      have hi : j.val < ($p).k := hj
      obtain ⟨l, hl, hnext⟩ := next8 j _ hj
      obtain ⟨i, he, vi⟩ := into_idx j
      rw [← vi] at hv hbound hi
      obtain ⟨z, c, hv', hscan⟩ := $scan a i y k hi hbound hv
      have hc := hv'.1
      obtain ⟨b, hb, vb⟩ := as_byte c (by omega)
      have hmax : ($p).omega + i.val ≤ Usize.max := by scalar_tac
      have hlen : z.val.length = ($p).omega + ($p).k := by rw [Array.property]; rfl
      rw [Array.property] at hlen
      obtain ⟨d, hd, vd⟩ := of_wp (Usize.add_spec (x := $offset) (y := i) hmax)
      change d.val = ($p).omega + i.val at vd
      obtain ⟨_, hwrite⟩ := write_at z d (by omega)
      refine ⟨l, z.set d b, c, hl, ?_, ?_⟩
      · rw [hl, ← vi]
        exact write_cut hv' vb vd hbound hi
      · unfold $body
        apply seq hnext
        apply seq he
        apply seq (show Mono.range_into_iter (⟨0#usize, 256#usize⟩ : core.ops.range.Range Usize) =
          ok ⟨0#usize, 256#usize⟩ from rfl)
        apply seq hscan
        apply seq hb
        apply seq hd
        apply seq hwrite
        rfl))

theorem pack44 : ∀ a, hintWeight (rows a) ≤ mlDsa44.omega →
    ∃ y, HintMlDsa44.bit_pack ⟨a⟩ = ok y ∧
      y.val.map (fun b => UInt8.ofNat b.val) = hintBitPack mlDsa44 (rows a) := by
  pack_proof mlDsa44 with HintMlDsa44.bit_pack and HintMlDsa44.bit_pack_loop0 and
    HintMlDsa44.bit_pack_loop0.body using scan44 offset 80#usize at
    typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.U8 and
    typenum.uint.UInt_119.Insts.TypenumMarker_traitsUnsigned.USIZE


theorem pack65 : ∀ a, hintWeight (rows a) ≤ mlDsa65.omega →
    ∃ y, Hint_1MlDsa65.bit_pack ⟨a⟩ = ok y ∧
      y.val.map (fun b => UInt8.ofNat b.val) = hintBitPack mlDsa65 (rows a) := by
  pack_proof mlDsa65 with Hint_1MlDsa65.bit_pack and Hint_1MlDsa65.bit_pack_loop0 and
    Hint_1MlDsa65.bit_pack_loop0.body using scan65 offset 55#usize at
    typenum.uint.UInt_21.Insts.TypenumMarker_traitsUnsigned.U8 and
    typenum.uint.UInt_123.Insts.TypenumMarker_traitsUnsigned.USIZE


theorem pack87 : ∀ a, hintWeight (rows a) ≤ mlDsa87.omega →
    ∃ y, Hint_2MlDsa87.bit_pack ⟨a⟩ = ok y ∧
      y.val.map (fun b => UInt8.ofNat b.val) = hintBitPack mlDsa87 (rows a) := by
  pack_proof mlDsa87 with Hint_2MlDsa87.bit_pack and Hint_2MlDsa87.bit_pack_loop0 and
    Hint_2MlDsa87.bit_pack_loop0.body using scan87 offset 75#usize at
    typenum.uint.UInt_33.Insts.TypenumMarker_traitsUnsigned.U8 and
    typenum.uint.UInt_5.Insts.TypenumMarker_traitsUnsigned.USIZE


end MlDsaGateB.HintPack
