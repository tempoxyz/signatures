import Aeneas
import MlDsaExtracted.Funs
import MlDsaExtracted.MontSpec
import MlDsaExtracted.ZetasSpec
import MlDsaExtracted.VcvioNttBridge

/-!
# Portable Montgomery NTT, Inverse NTT, and `dot_minus_portable` Refinement

Proves functional refinement and panic freedom for the extracted Rust portable NTT path:
- `module_lattice.montgomery.ntt` refines `MLDSA.Concrete.ntt`
- `module_lattice.montgomery.ntt_inverse` refines `MLDSA.Concrete.invNTT`
- `ml_dsa.ntt.dot_minus_portable` refines pointwise inner-product-minus in `Tq`

All proofs are over the Aeneas-extracted definitions with zero axioms or `sorry`.
-/



namespace MlDsaExtracted.NttPortableSpec

open Aeneas Aeneas.Std Result ControlFlow
open ml_dsa_extract_harness
open MlDsaExtracted.MontSpec
open MlDsaExtracted.ZetasSpec
open MlDsaExtracted.VcvioNttBridge

set_option maxHeartbeats 1600000
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option linter.unusedVariables false

local instance : Fact (Nat.Prime MLDSA.modulus) := ⟨MLDSA.modulus_prime⟩

private theorem bind_ok_prod {α β γ : Type _} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by simp [bind_ok]

private theorem bind_ok_prod3 {α β γ δ : Type _} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ) :
    (do let (x, y, z) ← ok (a, b, c); f x y z) = f a b c := by simp [bind_ok]

private theorem bind_ok_prod4 {α β γ δ ε : Type _} (a : α) (b : β) (c : γ) (d : δ)
    (f : α → β → γ → δ → Result ε) :
    (do let (x, y, z, w) ← ok (a, b, c, d); f x y z w) = f a b c d := by simp [bind_ok]

private theorem i32_bounds (x : I32) : -2147483648 ≤ x.val ∧ x.val ≤ 2147483647 := by
  have := x.hBounds
  change -2 ^ (32 - 1) ≤ x.val ∧ x.val < 2 ^ (32 - 1) at this
  omega

private theorem r_zmod_ne_zero : R_ZMOD ≠ 0 := by
  intro h0
  have := r_zmod_eq; rw [h0] at this
  have hval := congrArg ZMod.val this
  change 0 = 4193792 % 8380417 at hval
  omega

private theorem fqmul_lane_inv_spec (a b b_qinv : I32)
    (hb_qinv : b_qinv.bv = b.bv * QINV_I32.bv)
    (hb_bd : -4190208 ≤ b.val ∧ b.val ≤ 4190208) :
    ∃ r : I32,
      I32.Insts.Module_latticeMontgomeryLane.fqmul a b b_qinv 8380417#i32 = ok r ∧
      -8380416 ≤ r.val ∧ r.val ≤ 8380416 ∧
      ((r.val : Int) : MLDSA.Coeff) =
        ((a.val : Int) : MLDSA.Coeff) * ((b.val : Int) : MLDSA.Coeff) * R_ZMOD⁻¹ := by
  obtain ⟨r, hr, hlo, hhi, heq⟩ := fqmul_lane_spec a b b_qinv hb_qinv hb_bd
  refine ⟨r, hr, hlo, hhi, ?_⟩
  have : Fact (Nat.Prime MLDSA.modulus) := ⟨MLDSA.modulus_prime⟩
  have h1 := congrArg (· * R_ZMOD⁻¹) heq
  rw [mul_assoc, mul_inv_cancel₀ r_zmod_ne_zero, mul_one] at h1
  exact h1

private theorem numBits_ge_32 : 32 ≤ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> omega

private theorem i32_add_ok (a b : I32) (hlo : -2147483648 ≤ a.val + b.val) (hhi : a.val + b.val ≤ 2147483647) :
    ∃ c : I32, a + b = ok c ∧ c.val = a.val + b.val := by
  have hwp : a + b ⦃ r => r.val = a.val + b.val ⦄ := by
    step; omega
  exact of_wp hwp

private theorem i32_sub_ok (a b : I32) (hlo : -2147483648 ≤ a.val - b.val) (hhi : a.val - b.val ≤ 2147483647) :
    ∃ c : I32, a - b = ok c ∧ c.val = a.val - b.val := by
  have hwp : a - b ⦃ r => r.val = a.val - b.val ⦄ := by
    step; omega
  exact of_wp hwp

private theorem array_idx_ok {α : Type} {N : Usize} (a : Std.Array α N) (k : Usize) (hk : k.val < N.val) :
    Array.index_usize a k = ok (a.val[k.val]'(by rw [a.property]; exact hk)) := by
  have hwp : Array.index_usize a k ⦃ r => r = a.val[k.val]'(by rw [a.property]; exact hk) ⦄ := by
    step as ⟨r, hr⟩
    exact hr
  exact eq_ok_of_wp hwp

private theorem slice_idx_ok {α : Type} (a : Slice α) (k : Usize) (hk : k.val < a.val.length) :
    Slice.index_usize a k = ok (a.val[k.val]'hk) := by
  have hwp : Slice.index_usize a k ⦃ r => r = a.val[k.val]'hk ⦄ := by
    step as ⟨r, hr⟩; exact hr
  exact eq_ok_of_wp hwp

private theorem array_idx_mut_ok {α : Type} {N : Usize} (a : Std.Array α N) (k : Usize) (hk : k.val < N.val) :
    ∃ (x : α) (back : α → Std.Array α N),
      Array.index_mut_usize a k = ok (x, back) ∧
      ∀ v, (back v).val = a.val.set k.val v := by
  have hwp : Array.index_mut_usize a k ⦃ p => ∀ v, (p.2 v).val = a.val.set k.val v ⦄ := by
    apply WP.spec_mono (Array.index_mut_usize_spec a k (by scalar_tac))
    intro p hp v
    simp [hp.2]
  obtain ⟨⟨x, back⟩, hm, hb⟩ := of_wp hwp
  exact ⟨x, back, hm, hb⟩

private theorem montgomery_reduce_inv_spec (wide : I64)
    (hbd : -(2 ^ 31 * 8380417) ≤ wide.val ∧ wide.val < 2 ^ 31 * 8380417) :
    ∃ r : I32,
      module_lattice.montgomery.montgomery_reduce wide = ok r ∧
      -8380417 ≤ r.val ∧ r.val ≤ 8380417 ∧
      ((r.val : Int) : MLDSA.Coeff) = ((wide.val : Int) : MLDSA.Coeff) * R_ZMOD⁻¹ := by
  obtain ⟨r, hr, hlo, hhi, heq⟩ := montgomery_reduce_spec wide hbd
  refine ⟨r, hr, hlo, hhi, ?_⟩
  have h1 := congrArg (· * R_ZMOD⁻¹) heq
  rw [mul_assoc, mul_inv_cancel₀ r_zmod_ne_zero, mul_one] at h1
  exact h1

private theorem usize_add1_ok (k : Usize) (hk : k.val < 256) :
    ∃ k1 : Usize, k + 1#usize = ok k1 ∧ k1.val = k.val + 1 := by
  have hwp : k + 1#usize ⦃ r => r.val = k.val + 1 ⦄ := by step; scalar_tac
  exact of_wp hwp

private theorem usize_sub1_ok (k : Usize) (hk : 1 ≤ k.val) :
    ∃ k1 : Usize, k - 1#usize = ok k1 ∧ k1.val = k.val - 1 := by
  have hwp : k - 1#usize ⦃ r => r.val = k.val - 1 ⦄ := by step; scalar_tac
  exact of_wp hwp

private theorem iter_mut_next_some {T : Type} (it : core.slice.iter.IterMut T)
    (hlt : it.i < it.slice.val.length) :
    core.slice.iter.IteratorIterMut.next it =
      ok (some (it.slice.val[it.i]'hlt), { it with i := it.i + 1 },
        fun it' x => match x with
          | none => it'
          | some x => { it' with slice := it'.slice.setAtNat it.i x }) := by
  unfold core.slice.iter.IteratorIterMut.next
  have h1 : it.i < it.slice.len.val := by simp [Slice.len, hlt]
  split
  · rfl
  · exact absurd h1 ‹_›

private theorem iter_mut_next_none {T : Type} (it : core.slice.iter.IterMut T)
    (hge : ¬(it.i < it.slice.val.length)) :
    core.slice.iter.IteratorIterMut.next it = ok (none, it, fun it' _ => it') := by
  unfold core.slice.iter.IteratorIterMut.next
  have h1 : ¬(it.i < it.slice.len.val) := by simp [Slice.len, hge]
  split
  · exact absurd ‹_› h1
  · rfl

private theorem zip_next_some (iter : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32))
    (hlt1 : iter.fst.i < iter.fst.slice.val.length) (hlt2 : iter.snd.i < iter.snd.slice.val.length) :
    core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next iter =
      ok (some (iter.fst.slice.val[iter.fst.i]'hlt1, iter.snd.slice.val[iter.snd.i]'hlt2),
        { fst := { iter.fst with i := iter.fst.i + 1 }, snd := { iter.snd with i := iter.snd.i + 1 } },
        fun z' o => { z' with fst := match o.map Prod.fst with
          | none => z'.fst | some x => { z'.fst with slice := z'.fst.slice.setAtNat iter.fst.i x } },
        fun z' o => { z' with snd := match o.map Prod.snd with
          | none => z'.snd | some x => { z'.snd with slice := z'.snd.slice.setAtNat iter.snd.i x } }) := by
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next
  rw [iter_mut_next_some iter.fst hlt1, iter_mut_next_some iter.snd hlt2]
  simp [bind_ok]; constructor <;> (funext z' o; cases o <;> rfl)

private theorem prod_let {α β γ : Type _} (a : α) (b : β) (f : α → β → γ) :
    (let (x, y) := (a, b); f x y) = f a b := rfl

private theorem match_triple {α β γ δ : Type _} (a : α) (b : β) (c : γ) (f : α → β → γ → δ) :
    (let (x, y, z) := (a, b, c); f x y z) = f a b c := rfl

private theorem take_chunks_next_some
    (cem : core.slice.iter.ChunksExactMut I32) (cnt : Usize) (rem start stop : Nat)
    (hcnt : cnt.val = rem + 1) (hstart : cem.i = start) (hstop : start + cem.chunk_size = stop)
    (hstop_le : stop ≤ cem.slice.val.length) :
    core.iter.adapters.take.Take.Insts.CoreIterTraitsIteratorIterator.next { iter := cem, n := cnt } =
      ok (some (Slice.from ((cem.slice.val.drop start).take cem.chunk_size) (by
            have h1 : ((cem.slice.val.drop start).take cem.chunk_size).length ≤ cem.slice.val.length := by simp
            exact Nat.le_trans h1 cem.slice.property)),
        { iter := { cem with i := stop }, n := ⟨BitVec.ofNat System.Platform.numBits rem⟩ },
        fun t' o => match o with
          | none => t'
          | some s' =>
            let cur := t'.iter.slice.val
            let updated := cur.take start ++ s'.val ++ cur.drop stop
            if hlen : updated.length ≤ Usize.max then
              { t' with iter := { t'.iter with slice := Slice.from updated hlen } }
            else t') := by
  unfold core.iter.adapters.take.Take.Insts.CoreIterTraitsIteratorIterator.next
  simp only [hcnt, Nat.succ_ne_zero, ↓reduceIte, hstart, hstop, hstop_le, Nat.add_sub_cancel]
  congr 1; congr 1; congr 1; funext t' o; cases o <;> simp

private theorem split_at_mut_eq (block : Slice I32) (lenU : Usize) (hle : lenU.val ≤ block.val.length) :
    core.slice.Slice.split_at_mut block lenU =
      ok ((Slice.from (block.val.take lenU.val) (Nat.le_trans (by simp) block.property),
           Slice.from (block.val.drop lenU.val) (Nat.le_trans (by simp) block.property)),
        fun s' =>
          if h1 : s'.fst.val.length = (block.val.take lenU.val).length ∧
                  s'.snd.val.length = (block.val.drop lenU.val).length then
            Slice.from (s'.fst.val ++ s'.snd.val) (by
              have hlen : (s'.fst.val ++ s'.snd.val).length = block.val.length := by
                simp [h1.1, h1.2]; omega
              rw [hlen]; exact block.property)
          else block) := by
  unfold core.slice.Slice.split_at_mut
  have hle' : lenU ≤ block.length := by simp [Slice.length, hle]
  simp only [hle', ↓reduceDIte, List.splitAt_eq]

private theorem loop_step_cont {α β : Type} {body : α → Result (ControlFlow α β)}
    {a a' : α} {b : β} (h1 : body a = ok (cont a')) (h2 : loop body a' = ok b) :
    loop body a = ok b := by
  rw [loop.eq_1, h1, bind_ok]; exact h2

private theorem loop_step_done {α β : Type} {body : α → Result (ControlFlow α β)}
    {a : α} {b : β} (h : body a = ok (done b)) :
    loop body a = ok b := by
  rw [loop.eq_1, h, bind_ok]

-- ============================================================================
-- Helper: canonical Elem array <-> Fin 256 -> MLDSA.Coeff
-- ============================================================================

/-- Interpret a 256-element `Array Elem 256#usize` as a `Fin 256 → MLDSA.Coeff`. -/
def elemArrayToCoeffs (a : Std.Array module_lattice.algebra.Elem 256#usize) :
    Fin 256 → MLDSA.Coeff :=
  fun i => ((a.val[i.val]'(by rw [a.property]; exact i.isLt)).val : MLDSA.Coeff)

/-- Interpret a 256-element `Array I32 256#usize` as a `Fin 256 → MLDSA.Coeff`. -/
def i32ArrayToCoeffs (a : Std.Array I32 256#usize) :
    Fin 256 → MLDSA.Coeff :=
  fun i => ((a.val[i.val]'(by rw [a.property]; exact i.isLt)).val : MLDSA.Coeff)

/-- Every element of `a : Array I32 256` has absolute value at most `B`. -/
def i32ArrayBounded (a : Std.Array I32 256#usize) (B : Int) : Prop :=
  ∀ (j : Nat) (hj : j < 256),
    -B ≤ (a.val[j]'(by rw [a.property]; exact hj)).val ∧
    (a.val[j]'(by rw [a.property]; exact hj)).val ≤ B

/-- Every element of `a : Array Elem 256` is canonically reduced (`< q`). -/
def elemArrayCanonical (a : Std.Array module_lattice.algebra.Elem 256#usize) : Prop :=
  ∀ (j : Nat) (hj : j < 256),
    (a.val[j]'(by rw [a.property]; exact hj)).val < 8380417

private theorem elem_to_i32_val (e : module_lattice.algebra.Elem) (hlt : e.val < 8380417) :
    (⟨e.bv⟩ : I32).val = (e.val : Int) := by
  change e.bv.toInt = (e.val : Int)
  rw [BitVec.toInt_eq_toNat_cond]
  have hnat : e.bv.toNat = e.val := rfl
  rw [hnat]
  have h2 : 2 * e.val < 2 ^ 32 := by omega
  simp only [h2, ↓reduceIte]

private theorem array_from_fn_elem_spec (input : module_lattice.algebra.Polynomial)
    (hcan : elemArrayCanonical input) :
    ∃ f : Std.Array I32 256#usize,
      Aeneas.Std.Mono.array_from_fn input = ok f ∧
      i32ArrayBounded f Q_INT ∧
      ∀ i : Fin 256, i32ArrayToCoeffs f i = elemArrayToCoeffs input i := by
  let f : Std.Array I32 256#usize := Array.from (input.val.map (fun x => (⟨x.bv⟩ : I32))) (by rw [List.length_map]; exact input.property)
  have hget : ∀ (j : Nat) (hj : j < 256),
      (f.val[j]'(by rw [f.property]; exact hj)).val =
      ((input.val[j]'(by rw [input.property]; exact hj)).val : Int) := by
    intro j hj
    have heq : f.val[j]'(by rw [f.property]; exact hj) =
        (⟨(input.val[j]'(by rw [input.property]; exact hj)).bv⟩ : I32) := by
      simp [f]
    rw [heq]
    exact elem_to_i32_val _ (hcan j hj)
  refine ⟨f, rfl, ?_, ?_⟩
  · intro j hj
    have hlt := hcan j hj
    rw [hget j hj]; unfold Q_INT; omega
  · intro i
    unfold i32ArrayToCoeffs elemArrayToCoeffs
    rw [hget i.val i.isLt]; norm_cast

-- ============================================================================
-- Generic Forward Inner Loop (Zip of two IterMut I32 of equal length len)
-- ============================================================================

private theorem fwd_inner_loop_spec
    (zeta zeta_qinv : I32)
    (hz_lo : -4190208 ≤ zeta.val) (hz_hi : zeta.val ≤ 4190208)
    (hz_qinv : zeta_qinv.bv = zeta.bv * QINV_I32.bv)
    (t : core.iter.adapters.take.Take (core.slice.iter.ChunksExactMut I32))
    (B : Int) (hB : 0 ≤ B) (hB_max : B + Q_INT ≤ 2147483647)
    (len : Nat) :
    ∀ (rem : Nat)
      (back : Slice I32 → core.iter.adapters.take.Take (core.slice.iter.ChunksExactMut I32) →
        core.slice.iter.ChunksExactMut I32)
      (iter : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32))
      (back1 back2 : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32) →
        core.slice.iter.IterMut I32)
      (hlen1 : iter.fst.slice.val.length = len)
      (hlen2 : iter.snd.slice.val.length = len),
      iter.fst.i = iter.snd.i →
      iter.fst.i + rem = len →
      (∀ (j : Nat) (hj : j < len), iter.fst.i ≤ j →
        -B ≤ (iter.fst.slice.val[j]'(by omega)).val ∧ (iter.fst.slice.val[j]'(by omega)).val ≤ B ∧
        -B ≤ (iter.snd.slice.val[j]'(by omega)).val ∧ (iter.snd.slice.val[j]'(by omega)).val ≤ B) →
      ∃ (z2 : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32))
        (b1_out b2_out : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32) →
          core.slice.iter.IterMut I32)
        (b_out : Slice I32 → core.slice.iter.ChunksExactMut I32 → core.slice.iter.ChunksExactMut I32),
        module_lattice.montgomery.ntt_layer_loop0_loop0 back back1 back2 8380417#i32 t zeta zeta_qinv iter =
          ok (t.iter, t.n, z2, b_out, b1_out, b2_out) ∧
        (∀ s cem, b_out s cem = back s { t with iter := cem }) ∧
        z2.fst.slice.val.length = len ∧
        z2.snd.slice.val.length = len ∧
        (∃ (lo_res hi_res : Slice I32) (hlo_len : lo_res.val.length = len) (hhi_len : hi_res.val.length = len),
          (b1_out z2 = back1 { iter with fst := { z2.fst with slice := lo_res } }) ∧
          (b2_out z2 = back2 { iter with snd := { z2.snd with slice := hi_res } }) ∧
          (∀ (j : Nat) (hj : j < len), j < iter.fst.i →
            lo_res.val[j]'(by omega) = iter.fst.slice.val[j]'(by omega) ∧
            hi_res.val[j]'(by omega) = iter.snd.slice.val[j]'(by omega)) ∧
          (∀ (j : Nat) (hj : j < len), iter.fst.i ≤ j →
            let a := iter.fst.slice.val[j]'(by omega)
            let b := iter.snd.slice.val[j]'(by omega)
            let a' := lo_res.val[j]'(by omega)
            let b' := hi_res.val[j]'(by omega);
            -(B + Q_INT) ≤ a'.val ∧ a'.val ≤ B + Q_INT ∧
            -(B + Q_INT) ≤ b'.val ∧ b'.val ≤ B + Q_INT ∧
            ((a'.val : Int) : MLDSA.Coeff) = ((a.val : Int) : MLDSA.Coeff) +
              ((b.val : Int) : MLDSA.Coeff) * ((zeta.val : Int) : MLDSA.Coeff) * R_ZMOD⁻¹ ∧
            ((b'.val : Int) : MLDSA.Coeff) = ((a.val : Int) : MLDSA.Coeff) -
              ((b.val : Int) : MLDSA.Coeff) * ((zeta.val : Int) : MLDSA.Coeff) * R_ZMOD⁻¹)) := by
  intro rem
  induction rem with
  | zero =>
    intro back iter back1 back2 hlen1 hlen2 hi hsum _
    have hge1 : ¬(iter.fst.i < iter.fst.slice.val.length) := by omega
    have hge2 : ¬(iter.snd.i < iter.snd.slice.val.length) := by omega
    have hnext : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next iter =
        ok (none, iter, fun z' _ => z', fun z' _ => z') := by
      unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next
      unfold core.slice.iter.IteratorIterMut.next
      simp [hge1, hge2, bind_ok]
    refine ⟨iter, fun (z : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32)) => back1 { iter with fst := z.fst }, fun (z : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32)) => back2 { iter with snd := z.snd },
      fun s cem => back s { t with iter := cem }, ?_, fun _ _ => rfl, hlen1, hlen2,
      ⟨iter.fst.slice, iter.snd.slice, hlen1, hlen2, rfl, rfl,
        fun j hj _ => ⟨rfl, rfl⟩, fun j hj hge => by omega⟩⟩
    unfold module_lattice.montgomery.ntt_layer_loop0_loop0
    apply loop_step_done
    dsimp only; unfold module_lattice.montgomery.ntt_layer_loop0_loop0.body
    rw [hnext, bind_ok_prod4]
  | succ rem ih =>
    intro back iter back1 back2 hlen1 hlen2 hi hsum hbd
    set idx := iter.fst.i
    have hlt1 : iter.fst.i < iter.fst.slice.val.length := by omega
    have hlt2 : iter.snd.i < iter.snd.slice.val.length := by omega
    set a := iter.fst.slice.val[idx]'(by omega)
    set b := iter.snd.slice.val[idx]'(by omega)
    have hab := hbd idx (by omega) (le_refl _)
    obtain ⟨t1, ht1, ht1_lo, ht1_hi, ht1_eq⟩ := fqmul_lane_inv_spec b zeta zeta_qinv hz_qinv ⟨hz_lo, hz_hi⟩
    have ha_bd : -B ≤ a.val ∧ a.val ≤ B := ⟨hab.1, hab.2.1⟩
    obtain ⟨a1, ha1, ha1_val⟩ := i32_add_ok a t1 (by unfold Q_INT at hB_max; omega) (by unfold Q_INT at hB_max; omega)
    obtain ⟨b1, hb1, hb1_val⟩ := i32_sub_ok a t1 (by unfold Q_INT at hB_max; omega) (by unfold Q_INT at hB_max; omega)
    let iter1 : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32) :=
      { fst := { iter.fst with i := iter.fst.i + 1 }, snd := { iter.snd with i := iter.snd.i + 1 } }
    let back_next : Slice I32 → core.iter.adapters.take.Take (core.slice.iter.ChunksExactMut I32) →
        core.slice.iter.ChunksExactMut I32 :=
      fun s t2 => let ⟨cem, _⟩ := t2; back s { t with iter := cem }
    let back1_next : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32) →
        core.slice.iter.IterMut I32 :=
      fun (z : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32)) => back1 { iter with fst := { z.fst with slice := z.fst.slice.setAtNat iter.fst.i a1 } }
    let back2_next : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32) →
        core.slice.iter.IterMut I32 :=
      fun (z : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32)) => back2 { iter with snd := { z.snd with slice := z.snd.slice.setAtNat iter.snd.i b1 } }
    have hnext := zip_next_some iter hlt1 hlt2
    have hb_idx_eq : iter.snd.slice.val[iter.snd.i]'hlt2 = b := by congr 1; exact hi.symm
    rw [hb_idx_eq] at hnext
    obtain ⟨z2, b1_out, b2_out, b_out, hloop, hb_out, hz2_1, hz2_2,
      ⟨lo_res, hi_res, hlo_len, hhi_len, hb1_eq, hb2_eq, hpre, hpost⟩⟩ :=
      ih back_next iter1 back1_next back2_next hlen1 hlen2 (by dsimp [iter1]; omega) (by dsimp [iter1]; omega)
        (fun j hj hge => hbd j hj (by dsimp [iter1] at hge; omega))
    let lo_res' : Slice I32 := lo_res.setAtNat idx a1
    let hi_res' : Slice I32 := hi_res.setAtNat idx b1
    refine ⟨z2, b1_out, b2_out, b_out, ?_, ?_, hz2_1, hz2_2, ⟨lo_res', hi_res', ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · unfold module_lattice.montgomery.ntt_layer_loop0_loop0
      apply loop_step_cont (a' := (back_next, back1_next, back2_next, iter1))
      · dsimp only; unfold module_lattice.montgomery.ntt_layer_loop0_loop0.body
        rw [hnext, bind_ok_prod4]; dsimp only
        unfold I32.Insts.CoreOpsArithSubI32.sub I32.Insts.CoreOpsArithAddI32.add
        calc _ = (do let t1 ← I32.Insts.Module_latticeMontgomeryLane.fqmul b zeta zeta_qinv 8380417#i32; let b1 ← a - t1; let a1 ← a + t1; ok (cont (back_next, fun (z : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32)) => back1 { iter with fst := { z.fst with slice := z.fst.slice.setAtNat iter.fst.i a1 } }, fun (z : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32)) => back2 { iter with snd := { z.snd with slice := z.snd.slice.setAtNat iter.snd.i b1 } }, iter1))) := rfl
          _ = _ := by rw [ht1, bind_tc_ok, hb1, bind_tc_ok, ha1, bind_tc_ok]
      · exact hloop
    · intro s cem; exact hb_out s cem
    · simp [lo_res', Slice.setAtNat, hlo_len]
    · simp [hi_res', Slice.setAtNat, hhi_len]
    · exact hb1_eq
    · rw [hb2_eq]; dsimp [back2_next, hi_res']; rw [← hi]
    · intro j hj hlt
      have hne : j ≠ idx := by omega
      have h1 : lo_res'.val[j]'(by simp [lo_res', Slice.setAtNat, hlo_len, hj]) =
          lo_res.val[j]'(by omega) := by
        simp [lo_res', Slice.setAtNat, List.getElem_set_ne (Ne.symm hne)]
      have h2 : hi_res'.val[j]'(by simp [hi_res', Slice.setAtNat, hhi_len, hj]) =
          hi_res.val[j]'(by omega) := by
        simp [hi_res', Slice.setAtNat, List.getElem_set_ne (Ne.symm hne)]
      rw [h1, h2]
      exact hpre j hj (by dsimp [iter1]; omega)
    · intro j hj hge
      by_cases hjeq : j = idx
      · subst hjeq
        have h1 : lo_res'.val[idx]'(by simp [lo_res', Slice.setAtNat, hlo_len, hj]) = a1 := by
          simp [lo_res', Slice.setAtNat, hlo_len, hj]
        have h2 : hi_res'.val[idx]'(by simp [hi_res', Slice.setAtNat, hhi_len, hj]) = b1 := by
          simp [hi_res', Slice.setAtNat, hhi_len, hj]
        dsimp only; rw [h1, h2]
        have ha_bd : -B ≤ a.val ∧ a.val ≤ B := ⟨hab.1, hab.2.1⟩
        refine ⟨by unfold Q_INT; omega, by unfold Q_INT; omega,
          by unfold Q_INT; omega, by unfold Q_INT; omega, ?_, ?_⟩
        · rw [ha1_val]; push_cast; rw [ht1_eq]; rfl
        · rw [hb1_val]; push_cast; rw [ht1_eq]; rfl
      · have hne : j ≠ idx := hjeq
        have h1 : lo_res'.val[j]'(by simp [lo_res', Slice.setAtNat, hlo_len, hj]) =
            lo_res.val[j]'(by omega) := by
          simp [lo_res', Slice.setAtNat, List.getElem_set_ne (Ne.symm hne)]
        have h2 : hi_res'.val[j]'(by simp [hi_res', Slice.setAtNat, hhi_len, hj]) =
            hi_res.val[j]'(by omega) := by
          simp [hi_res', Slice.setAtNat, List.getElem_set_ne (Ne.symm hne)]
        dsimp only; rw [h1, h2]
        exact hpost j hj (by dsimp [iter1]; omega)

-- ============================================================================
-- Generic Forward Layer (works for all 8 stages s : Fin 8)
-- ============================================================================

private def fwdLayerBody (lenU : Usize)
    (zetas : module_lattice.montgomery.Zetas) (q : I32)
    (back : core.slice.iter.ChunksExactMut I32 → core.slice.iter.ChunksExactMut I32)
    (k : Usize) (cem : core.slice.iter.ChunksExactMut I32) (i : Usize) := do
  let (o, t, next_back) ←
    core.iter.adapters.take.Take.Insts.CoreIterTraitsIteratorIterator.next { iter := cem, n := i }
  match o with
  | none => ok (done (k, back (next_back t none).iter))
  | some block =>
    let zeta ← Array.index_usize zetas.zetas k
    let zeta_qinv ← Array.index_usize zetas.zetas_qinv k
    let k1 ← k + 1#usize
    let ((lo, hi), split_at_mut_back) ← core.slice.Slice.split_at_mut block lenU
    let (im, iter_mut_back) ← core.slice.Slice.iter_mut lo
    let (im1, iter_mut_back1) ← core.slice.Slice.iter_mut hi
    let (z, iter_zip_mut_back, iter_zip_mut_back1) ← Aeneas.Std.Mono.iter_zip_mut im im1
    let (z1, into_iter_back, into_iter_back1) ←
      core.iter.adapters.zip.Zip.Insts.CoreIterTraitsCollectIntoIterator.into_iter z
    let (cem1, i1, z2, back1, back2, back3) ←
      module_lattice.montgomery.ntt_layer_loop0_loop0
        (fun s t1 => (next_back t1 (some s)).iter)
        (fun z3 => let ⟨im2, _⟩ := z3; im2) (fun z3 => let ⟨_, im2⟩ := z3; im2)
        q t zeta zeta_qinv z1
    ok (cont
      (fun cem2 =>
        let im2 := back3 z2
        let im3 := back2 z2
        let (_, im4) := iter_zip_mut_back1 { z with snd := (into_iter_back1 { z1 with snd := im2 }).snd }
        let (im5, _) := iter_zip_mut_back { z with fst := (into_iter_back { z1 with fst := im3 }).fst }
        let s := iter_mut_back1 im4
        let s1 := iter_mut_back im5
        let s2 := split_at_mut_back (s1, s)
        let cem3 := back1 s2 cem2
        back cem3, k1, cem1, i1))

private def fwdLayerFn (lenU countU : Usize)
    (f : Std.Array I32 256#usize) (zetas : module_lattice.montgomery.Zetas) (k : Usize) :
    Result ((Std.Array I32 256#usize) × Usize) := do
  let p ← module_lattice.montgomery.params
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut f)
  let i ← 2#usize * lenU
  let (cem, chunks_exact_mut_back) ← core.slice.Slice.chunks_exact_mut s i
  let (t, iter_take_mut_back) ← Aeneas.Std.Mono.iter_take_mut cem countU
  let (t1, into_iter_back) ←
    core.iter.adapters.take.Take.Insts.CoreIterTraitsCollectIntoIterator.into_iter t
  let (k1, back) ←
    loop (fun (st : (core.slice.iter.ChunksExactMut I32 → core.slice.iter.ChunksExactMut I32) × Usize × core.slice.iter.ChunksExactMut I32 × Usize) => let (b1, k1, c1, i1) := st; fwdLayerBody lenU zetas p.q b1 k1 c1 i1)
      (fun cem1 => cem1, k, t1.iter, t1.n)
  let cem1 := iter_take_mut_back { t with iter := (into_iter_back { t1 with iter := back }).iter }
  let s1 := chunks_exact_mut_back cem1
  let f1 := to_slice_mut_back s1
  ok (f1, k1)

private theorem fwdLayerLoop_spec (s : Fin 8) (lenU : Usize)
    (hlenU : lenU.val = 2 ^ (7 - s.val))
    (zetas : module_lattice.montgomery.Zetas)
    (hzetas : ∀ (idx : Nat) (hidx : idx < 256),
      let zk := zetas.zetas.val[idx]'(by rw [zetas.zetas.property]; exact hidx)
      let zqk := zetas.zetas_qinv.val[idx]'(by rw [zetas.zetas_qinv.property]; exact hidx);
      -4190208 ≤ zk.val ∧ zk.val ≤ 4190208 ∧
      ((zk.val : Int) : MLDSA.Coeff) = vcvioZeta idx * R_ZMOD ∧
      zqk.bv = zk.bv * QINV_I32.bv)
    (B : Int) (hB : 0 ≤ B) (hB_max : B + Q_INT ≤ 2147483647)
    (f0 : Slice I32) (hf0_len : f0.val.length = 256)
    (hf0_bd : ∀ (j : Nat) (hj : j < 256),
      -B ≤ (f0.val[j]'(by omega)).val ∧ (f0.val[j]'(by omega)).val ≤ B) :
    ∀ (rem : Nat)
      (back : core.slice.iter.ChunksExactMut I32 → core.slice.iter.ChunksExactMut I32)
      (k : Usize) (cem : core.slice.iter.ChunksExactMut I32) (cnt : Usize),
      cem.slice = f0 →
      cem.chunk_size = 2 * lenU.val →
      cnt.val = rem →
      rem ≤ 2 ^ s.val →
      cem.i = (2 ^ s.val - rem) * (2 * lenU.val) →
      k.val = 2 ^ s.val + (2 ^ s.val - rem) →
      ∃ (k_out : Usize) (res : Slice I32) (hres_len : res.val.length = 256),
        loop (fun (b1, k1, c1, i1) => fwdLayerBody lenU zetas 8380417#i32 b1 k1 c1 i1)
          (back, k, cem, cnt) = ok (k_out, back { cem with i := 256, slice := res }) ∧
        k_out.val = 2 ^ (s.val + 1) ∧
        (∀ (j : Nat) (hj : j < 256), j < (2 ^ s.val - rem) * (2 * lenU.val) →
          res.val[j]'(by omega) = f0.val[j]'(by omega)) ∧
        (∀ (grp : Nat) (hgrp : grp < 2 ^ s.val) (r : Nat) (hr : r < lenU.val),
          2 ^ s.val - rem ≤ grp →
          let i1 := grp * (2 * lenU.val) + r
          let i2 := grp * (2 * lenU.val) + lenU.val + r
          have hi1 : i1 < 256 := by
            have hst := (stage_idx_lt_256 s grp hgrp r (by omega)).1; rw [← hlenU] at hst; omega
          have hi2 : i2 < 256 := by
            have hst := (stage_idx_lt_256 s grp hgrp r (by omega)).2; rw [← hlenU] at hst; omega
          let v1 := res.val[i1]'(by omega)
          let v2 := res.val[i2]'(by omega);
          -(B + Q_INT) ≤ v1.val ∧ v1.val ≤ B + Q_INT ∧
          -(B + Q_INT) ≤ v2.val ∧ v2.val ≤ B + Q_INT ∧
          ((v1.val : Int) : MLDSA.Coeff) =
            vcvioForwardStage s (fun idx => ((f0.val[idx.val]'(by omega)).val : MLDSA.Coeff)) ⟨i1, hi1⟩ ∧
          ((v2.val : Int) : MLDSA.Coeff) =
            vcvioForwardStage s (fun idx => ((f0.val[idx.val]'(by omega)).val : MLDSA.Coeff)) ⟨i2, hi2⟩) := by
  have hshape : 2 ^ s.val * (2 * lenU.val) = 256 := by
    rw [hlenU]
    have h1 : s.val < 8 := s.isLt
    have h2 : 2 ^ s.val * (2 * 2 ^ (7 - s.val)) = 2 ^ (s.val + 1 + (7 - s.val)) := by
      rw [← pow_succ', ← pow_add]; ring_nf
    have h3 : s.val + 1 + (7 - s.val) = 8 := by omega
    rw [h2, h3]; norm_num
  intro rem
  induction rem with
  | zero =>
    intro back k cem cnt hslice hcs hcnt _ hci hk
    have hcnt0 : cnt.val = 0 := hcnt
    have hci256 : cem.i = 256 := by
      have hg : 2 ^ s.val - 0 = 2 ^ s.val := by omega
      rw [hg] at hci; rw [hci, hshape]
    have hnext : core.iter.adapters.take.Take.Insts.CoreIterTraitsIteratorIterator.next { iter := cem, n := cnt } =
        ok (none, { iter := cem, n := cnt }, fun t' _ => t') := by
      unfold core.iter.adapters.take.Take.Insts.CoreIterTraitsIteratorIterator.next
      simp [hcnt0]
    refine ⟨k, f0, hf0_len, ?_, by rw [hk, pow_succ]; omega, fun j hj _ => rfl,
      fun grp hgrp _ _ hge => by omega⟩
    apply loop_step_done
    dsimp only; unfold fwdLayerBody
    rw [hnext, bind_tc_ok]; dsimp only
    congr 3; cases cem; simp at hslice hci256; subst hslice; subst hci256; rfl
  | succ rem ih =>
    intro back k cem cnt hslice hcs hcnt hrem hci hk
    set g := 2 ^ s.val - (rem + 1)
    have hg_lt : g < 2 ^ s.val := by omega
    have hg1_le : (g + 1) * (2 * lenU.val) ≤ 256 := by
      have := Nat.mul_le_mul_right (2 * lenU.val) hg_lt; rw [hshape] at this; exact this
    have hmul_eq : (g + 1) * (2 * lenU.val) = g * (2 * lenU.val) + 2 * lenU.val := by ring
    have hcnt_ne : cnt.val ≠ 0 := by omega
    have hstart : cem.i = g * (2 * lenU.val) := hci
    have hstop_le : cem.i + cem.chunk_size ≤ cem.slice.val.length := by
      rw [hstart, hcs, hslice, hf0_len]
      have h1 : (g + 1) * (2 * lenU.val) ≤ 2 ^ s.val * (2 * lenU.val) :=
        Nat.mul_le_mul_right _ hg_lt
      rw [Nat.add_mul, one_mul] at h1; omega
    let blockList := (f0.val.drop (g * (2 * lenU.val))).take (2 * lenU.val)
    have hblock_len : blockList.length = 2 * lenU.val := by
      simp only [blockList, List.length_take, List.length_drop, hf0_len]
      have h1 : (g + 1) * (2 * lenU.val) ≤ 256 := by
        have := Nat.mul_le_mul_right (2 * lenU.val) hg_lt; rw [hshape] at this; exact this
      rw [Nat.add_mul, one_mul] at h1; omega
    let block : Slice I32 := Slice.from blockList (by
      have : blockList.length ≤ f0.val.length := by simp [blockList]
      exact Nat.le_trans this f0.property)
    let cem1 : core.slice.iter.ChunksExactMut I32 := { cem with i := (g + 1) * (2 * lenU.val) }
    let cnt1 : Usize := ⟨BitVec.ofNat System.Platform.numBits rem⟩
    have hcnt1_val : cnt1.val = rem := by
      change (BitVec.ofNat System.Platform.numBits rem).toNat = rem
      rw [BitVec.toNat_ofNat]
      have h2 : rem < 2 ^ System.Platform.numBits := by
        have hlt : rem < 256 := by
          have : 2 ^ s.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide : 0 < 2) (by have := s.isLt; omega)
          omega
        have := numBits_ge_32
        have : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by decide : 0 < 2) this
        omega
      exact Nat.mod_eq_of_lt h2
    have htake_next : core.iter.adapters.take.Take.Insts.CoreIterTraitsIteratorIterator.next { iter := cem, n := cnt } =
        ok (some block, { iter := cem1, n := cnt1 },
          fun t' o => match o with
            | none => t'
            | some s' =>
              let cur := t'.iter.slice.val
              let updated := cur.take (g * (2 * lenU.val)) ++ s'.val ++ cur.drop ((g + 1) * (2 * lenU.val))
              if hlen : updated.length ≤ Usize.max then
                { t' with iter := { t'.iter with slice := Slice.from updated hlen } }
              else t') := by
      have hstop_eq : g * (2 * lenU.val) + cem.chunk_size = (g + 1) * (2 * lenU.val) := by rw [hcs]; ring
      have hstop_le' : (g + 1) * (2 * lenU.val) ≤ cem.slice.val.length := by rw [← hstop_eq, ← hstart]; exact hstop_le
      have h := take_chunks_next_some cem cnt rem (g * (2 * lenU.val)) ((g + 1) * (2 * lenU.val)) hcnt hstart hstop_eq hstop_le'
      simpa [block, blockList, hslice, hcs, cem1, cnt1] using h
    have hk_lt : k.val < 256 := by
      have h1 : 2 ^ s.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide : 0 < 2) (by have := s.isLt; omega)
      omega
    have hzeta_idx := array_idx_ok zetas.zetas k hk_lt
    have hzqi_idx := array_idx_ok zetas.zetas_qinv k hk_lt
    obtain ⟨k1, hk1, hk1_val⟩ := usize_add1_ok k hk_lt
    have hlen_le_blk : lenU.val ≤ block.val.length := by simp [block, hblock_len]; omega
    let lo : Slice I32 := Slice.from (block.val.take lenU.val) (by
      have h1 : (block.val.take lenU.val).length ≤ block.val.length := by simp
      exact Nat.le_trans h1 block.property)
    let hi : Slice I32 := Slice.from (block.val.drop lenU.val) (by
      have h1 : (block.val.drop lenU.val).length ≤ block.val.length := by simp
      exact Nat.le_trans h1 block.property)
    have hlo_len : lo.val.length = lenU.val := by simp [lo, block, hblock_len]; omega
    have hhi_len : hi.val.length = lenU.val := by simp [hi, block, hblock_len]; omega
    have hsplit := split_at_mut_eq block lenU hlen_le_blk
    set zk := zetas.zetas.val[k.val]'(by rw [zetas.zetas.property]; exact hk_lt)
    set zqk := zetas.zetas_qinv.val[k.val]'(by rw [zetas.zetas_qinv.property]; exact hk_lt)
    have hzk := hzetas k.val hk_lt
    let zInit : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32) :=
      { fst := { slice := lo, i := 0 }, snd := { slice := hi, i := 0 } }
    have hlo_get : ∀ (r : Nat) (hr : r < lenU.val),
        lo.val[r]'(by omega) = f0.val[g * (2 * lenU.val) + r]'(by
          have hst := (stage_idx_lt_256 s g hg_lt r (by omega)).1; rw [← hlenU] at hst; omega) := by
      intro r hr
      simp [lo, block, blockList, List.getElem_take, List.getElem_drop]
    have hhi_get : ∀ (r : Nat) (hr : r < lenU.val),
        hi.val[r]'(by omega) = f0.val[g * (2 * lenU.val) + lenU.val + r]'(by
          have hst := (stage_idx_lt_256 s g hg_lt r (by omega)).2; rw [← hlenU] at hst; omega) := by
      intro r hr
      simp only [hi, block, Slice.from_val, blockList, List.getElem_drop, List.getElem_take]
      congr 1; omega
    obtain ⟨z2, b1_out, b2_out, b_out, hinner, hb_out, hz2_1, hz2_2,
      ⟨lo_res, hi_res, hlo_res_len, hhi_res_len, hb1_eq, hb2_eq, _, hpost_inner⟩⟩ :=
      fwd_inner_loop_spec zk zqk hzk.1 hzk.2.1 hzk.2.2.2
        { iter := cem1, n := cnt1 }
        B hB hB_max lenU.val lenU.val
        (fun s' t1 => (match some s' with
          | none => t1
          | some s'' =>
            let cur := t1.iter.slice.val
            let updated := cur.take (g * (2 * lenU.val)) ++ s''.val ++ cur.drop ((g + 1) * (2 * lenU.val))
            if hlen : updated.length ≤ Usize.max then
              { t1 with iter := { t1.iter with slice := Slice.from updated hlen } }
            else t1).iter)
        zInit
        (fun z3 => z3.fst) (fun z3 => z3.snd)
        hlo_len hhi_len rfl (by simp [zInit])
        (fun r hr _ => by
          dsimp only [zInit]
          rw [hlo_get r hr, hhi_get r hr]
          have hst1 := (stage_idx_lt_256 s g hg_lt r (by omega)).1; rw [← hlenU] at hst1
          have hst2 := (stage_idx_lt_256 s g hg_lt r (by omega)).2; rw [← hlenU] at hst2
          exact ⟨(hf0_bd _ hst1).1, (hf0_bd _ hst1).2, (hf0_bd _ hst2).1, (hf0_bd _ hst2).2⟩)
    let block_res : Slice I32 := Slice.from (lo_res.val ++ hi_res.val) (by
      have hlen : (lo_res.val ++ hi_res.val).length = 2 * lenU.val := by
        simp [hlo_res_len, hhi_res_len]; omega
      have hb : blockList.length ≤ f0.val.length := by simp [blockList]
      have hf := f0.property; omega)
    let back_next : core.slice.iter.ChunksExactMut I32 → core.slice.iter.ChunksExactMut I32 :=
      fun cem2 =>
        let cur := cem2.slice.val
        let updated := cur.take (g * (2 * lenU.val)) ++ block_res.val ++ cur.drop ((g + 1) * (2 * lenU.val))
        if hlen : updated.length ≤ Usize.max then
          back { cem2 with slice := Slice.from updated hlen }
        else back cem2
    obtain ⟨k_out, res_next, hres_len, hloop_next, hk_out, hpre_next, hpost_next⟩ :=
      ih back_next k1 cem1 cnt1 hslice hcs hcnt1_val (by omega)
        (by dsimp [cem1]; congr 1; omega) (by rw [hk1_val, hk]; omega)
    let res_val := res_next.val.take (g * (2 * lenU.val)) ++ block_res.val ++ res_next.val.drop ((g + 1) * (2 * lenU.val))
    have hres_val_len : res_val.length = 256 := by
      simp only [res_val, List.length_append, List.length_take, List.length_drop, hres_len, block_res,
        Slice.from_val, hlo_res_len, hhi_res_len]
      have h1 : (g + 1) * (2 * lenU.val) ≤ 256 := by
        have := Nat.mul_le_mul_right (2 * lenU.val) hg_lt; rw [hshape] at this; exact this
      rw [Nat.add_mul, one_mul] at h1; omega
    let res : Slice I32 := Slice.from res_val (by rw [hres_val_len, ← hf0_len]; exact f0.property)
    have hres_len_eq : res.val.length = 256 := by simpa [res] using hres_val_len
    have hres_get_lt : ∀ (j : Nat) (hj : j < 256), j < g * (2 * lenU.val) →
        res.val[j]'(by omega) = f0.val[j]'(by omega) := by
      intro j hj hlt
      have h1 : res.val[j]'(by omega) = res_next.val[j]'(by omega) := by
        simp only [res, Slice.from_val, res_val]
        rw [List.getElem_append_left (by simp [hres_len]; omega)]
        rw [List.getElem_append_left (by simp [hres_len]; omega)]
        simp
      rw [h1]
      exact hpre_next j hj (by
        have : (2 ^ s.val - rem) * (2 * lenU.val) = (g + 1) * (2 * lenU.val) := by congr 1; omega
        rw [this, Nat.add_mul, one_mul]; omega)
    have hres_get_block_lo : ∀ (r : Nat) (hr : r < lenU.val),
        res.val[g * (2 * lenU.val) + r]'(by
          have hst := (stage_idx_lt_256 s g hg_lt r (by omega)).1; rw [← hlenU] at hst; omega) =
        lo_res.val[r]'(by omega) := by
      intro r hr
      simp only [res, Slice.from_val, res_val]
      have htake_len : (res_next.val.take (g * (2 * lenU.val))).length = g * (2 * lenU.val) := by
        simp only [List.length_take, hres_len]
        have h1 : (g + 1) * (2 * lenU.val) ≤ 256 := by
          have := Nat.mul_le_mul_right (2 * lenU.val) hg_lt; rw [hshape] at this; exact this
        rw [Nat.add_mul, one_mul] at h1; omega
      have hblk_len : block_res.val.length = 2 * lenU.val := by
        simp [block_res, hlo_res_len, hhi_res_len]; omega
      rw [List.getElem_append_left (by simp [htake_len, hblk_len]; omega)]
      rw [List.getElem_append_right (by omega)]
      simp only [htake_len, Nat.add_sub_cancel_left, block_res, Slice.from_val]
      rw [List.getElem_append_left (by omega)]
    have hres_get_block_hi : ∀ (r : Nat) (hr : r < lenU.val),
        res.val[g * (2 * lenU.val) + lenU.val + r]'(by
          have hst := (stage_idx_lt_256 s g hg_lt r (by omega)).2; rw [← hlenU] at hst; omega) =
        hi_res.val[r]'(by omega) := by
      intro r hr
      simp only [res, Slice.from_val, res_val]
      have htake_len : (res_next.val.take (g * (2 * lenU.val))).length = g * (2 * lenU.val) := by
        simp only [List.length_take, hres_len]
        have h1 : (g + 1) * (2 * lenU.val) ≤ 256 := by
          have := Nat.mul_le_mul_right (2 * lenU.val) hg_lt; rw [hshape] at this; exact this
        rw [Nat.add_mul, one_mul] at h1; omega
      have hblk_len : block_res.val.length = 2 * lenU.val := by
        simp [block_res, hlo_res_len, hhi_res_len]; omega
      rw [List.getElem_append_left (by simp [htake_len, hblk_len]; omega)]
      rw [List.getElem_append_right (by omega)]
      simp only [htake_len, block_res, Slice.from_val]
      have hsub : g * (2 * lenU.val) + lenU.val + r - g * (2 * lenU.val) = lenU.val + r := by omega
      simp only [hsub]
      rw [List.getElem_append_right (by omega)]
      simp [hlo_res_len]
    have hres_get_gt : ∀ (j : Nat) (hj : j < 256), (g + 1) * (2 * lenU.val) ≤ j →
        res.val[j]'(by omega) = res_next.val[j]'(by omega) := by
      intro j hj hge
      simp only [res, Slice.from_val, res_val]
      have htake_len : (res_next.val.take (g * (2 * lenU.val))).length = g * (2 * lenU.val) := by
        simp only [List.length_take, hres_len]
        have h1 : (g + 1) * (2 * lenU.val) ≤ 256 := by
          have := Nat.mul_le_mul_right (2 * lenU.val) hg_lt; rw [hshape] at this; exact this
        rw [Nat.add_mul, one_mul] at h1; omega
      have hblk_len : block_res.val.length = 2 * lenU.val := by
        simp [block_res, hlo_res_len, hhi_res_len]; omega
      have hleft_len : (res_next.val.take (g * (2 * lenU.val)) ++ block_res.val).length =
          (g + 1) * (2 * lenU.val) := by
        simp [htake_len, hblk_len]; ring
      rw [List.getElem_append_right (by omega)]
      simp only [hleft_len, List.getElem_drop]
      congr 1; omega
    refine ⟨k_out, res, hres_len_eq, ?_, hk_out, hres_get_lt, ?_⟩
    · apply loop_step_cont (a' := (back_next, k1, cem1, cnt1))
      · dsimp only; unfold fwdLayerBody
        rw [htake_next, bind_tc_ok]; dsimp only
        rw [hzeta_idx, bind_tc_ok, hzqi_idx, bind_tc_ok, hk1, bind_tc_ok, hsplit, bind_tc_ok]; dsimp only
        unfold core.slice.Slice.iter_mut Aeneas.Std.Mono.iter_zip_mut
          core.iter.adapters.zip.Zip.Insts.CoreIterTraitsCollectIntoIterator.into_iter
        simp only [bind_tc_ok]
        rw [hinner, bind_tc_ok]
        dsimp only
        congr 1; congr 1; congr 1; funext cem2
        simp only [hb_out, hb1_eq, hb2_eq]
        dsimp only [zInit, back_next]
        have hcond : lo_res.val.length = (block.val.take lenU.val).length ∧
            hi_res.val.length = (block.val.drop lenU.val).length := by
          simp [block, hblock_len, hlo_res_len, hhi_res_len]; omega
        simp only [hcond, and_self, ↓reduceDIte]
        split <;> rfl
      · rw [hloop_next]
        congr 2
        dsimp only [back_next]
        have hupd_le : (res_next.val.take (g * (2 * lenU.val)) ++ block_res.val ++ res_next.val.drop ((g + 1) * (2 * lenU.val))).length ≤ Usize.max := by change res_val.length ≤ Usize.max; rw [hres_val_len, ← hf0_len]; exact f0.property
        simp only [hupd_le, ↓reduceDIte]
        rfl
    · intro grp hgrp r hr hge
      by_cases hgrpeq : grp = g
      · subst hgrpeq
        dsimp only
        rw [hres_get_block_lo r hr, hres_get_block_hi r hr]
        have hp := hpost_inner r hr (Nat.zero_le r)
        dsimp only [zInit] at hp
        rw [hlo_get r hr, hhi_get r hr] at hp
        refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, ?_, ?_⟩
        · rw [hp.2.2.2.2.1]
          have hfl := vcvioForwardStage_left s (fun idx => ((f0.val[idx.val]'(by omega)).val : MLDSA.Coeff))
            g hg_lt r (by omega)
          dsimp only at hfl
          have heq_i1 : (⟨g * (2 * lenU.val) + r, by have hst := (stage_idx_lt_256 s g hg_lt r (by omega)).1; rw [← hlenU] at hst; exact hst⟩ : Fin 256) =
              ⟨g * (2 * 2 ^ (7 - s.val)) + r, (stage_idx_lt_256 s g hg_lt r (by omega)).1⟩ := by
            ext; simp [hlenU]
          rw [heq_i1, hfl, hzk.2.2.1, hk]
          have hmul : ((vcvioZeta (2 ^ s.val + g) * R_ZMOD) * R_ZMOD⁻¹) = vcvioZeta (2 ^ s.val + g) := by
            have hr_ne : R_ZMOD ≠ 0 := by
              intro h0
              have := r_zmod_eq; rw [h0] at this
              have hval := congrArg ZMod.val this
              change 0 = 4193792 % 8380417 at hval
              omega
            rw [mul_assoc, mul_inv_cancel₀ hr_ne, mul_one]
          have heq2 : f0.val[g * (2 * lenU.val) + lenU.val + r]'(by
              have hst := (stage_idx_lt_256 s g hg_lt r (by omega)).2; rw [← hlenU] at hst; omega) =
              f0.val[g * (2 * 2 ^ (7 - s.val)) + 2 ^ (7 - s.val) + r]'(by
              rw [hf0_len]; exact (stage_idx_lt_256 s g hg_lt r (by omega)).2) := by
            congr 1; simp [hlenU]
          have heq1 : f0.val[g * (2 * lenU.val) + r]'(by
              have hst := (stage_idx_lt_256 s g hg_lt r (by omega)).1; rw [← hlenU] at hst; omega) =
              f0.val[g * (2 * 2 ^ (7 - s.val)) + r]'(by
              rw [hf0_len]; exact (stage_idx_lt_256 s g hg_lt r (by omega)).1) := by
            congr 1; simp [hlenU]
          rw [heq1, heq2, mul_assoc, hmul]; ring
        · rw [hp.2.2.2.2.2]
          have hfr := vcvioForwardStage_right s (fun idx => ((f0.val[idx.val]'(by omega)).val : MLDSA.Coeff))
            g hg_lt r (by omega)
          dsimp only at hfr
          have heq_i2 : (⟨g * (2 * lenU.val) + lenU.val + r, by have hst := (stage_idx_lt_256 s g hg_lt r (by omega)).2; rw [← hlenU] at hst; exact hst⟩ : Fin 256) =
              ⟨g * (2 * 2 ^ (7 - s.val)) + 2 ^ (7 - s.val) + r, (stage_idx_lt_256 s g hg_lt r (by omega)).2⟩ := by
            ext; simp [hlenU]
          rw [heq_i2, hfr, hzk.2.2.1, hk]
          have hmul : ((vcvioZeta (2 ^ s.val + g) * R_ZMOD) * R_ZMOD⁻¹) = vcvioZeta (2 ^ s.val + g) := by
            have hr_ne : R_ZMOD ≠ 0 := by
              intro h0
              have := r_zmod_eq; rw [h0] at this
              have hval := congrArg ZMod.val this
              change 0 = 4193792 % 8380417 at hval
              omega
            rw [mul_assoc, mul_inv_cancel₀ hr_ne, mul_one]
          have heq2 : f0.val[g * (2 * lenU.val) + lenU.val + r]'(by
              have hst := (stage_idx_lt_256 s g hg_lt r (by omega)).2; rw [← hlenU] at hst; omega) =
              f0.val[g * (2 * 2 ^ (7 - s.val)) + 2 ^ (7 - s.val) + r]'(by
              rw [hf0_len]; exact (stage_idx_lt_256 s g hg_lt r (by omega)).2) := by
            congr 1; simp [hlenU]
          have heq1 : f0.val[g * (2 * lenU.val) + r]'(by
              have hst := (stage_idx_lt_256 s g hg_lt r (by omega)).1; rw [← hlenU] at hst; omega) =
              f0.val[g * (2 * 2 ^ (7 - s.val)) + r]'(by
              rw [hf0_len]; exact (stage_idx_lt_256 s g hg_lt r (by omega)).1) := by
            congr 1; simp [hlenU]
          rw [heq1, heq2, mul_assoc, hmul]; ring
      · have hge_next : 2 ^ s.val - rem ≤ grp := by omega
        have hi1_ge : (g + 1) * (2 * lenU.val) ≤ grp * (2 * lenU.val) + r := by
          have : (g + 1) * (2 * lenU.val) ≤ grp * (2 * lenU.val) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        have hi2_ge : (g + 1) * (2 * lenU.val) ≤ grp * (2 * lenU.val) + lenU.val + r := by omega
        dsimp only
        have hst1 := (stage_idx_lt_256 s grp hgrp r (by omega)).1; rw [← hlenU] at hst1
        have hst2 := (stage_idx_lt_256 s grp hgrp r (by omega)).2; rw [← hlenU] at hst2
        rw [hres_get_gt _ hst1 hi1_ge, hres_get_gt _ hst2 hi2_ge]
        exact hpost_next grp hgrp r hr hge_next

private theorem fwdLayerFn_spec (s : Fin 8) (lenU countU kU : Usize)
    (hlenU : lenU.val = 2 ^ (7 - s.val))
    (hcountU : countU.val = 2 ^ s.val)
    (hkU : kU.val = 2 ^ s.val)
    (zetas : module_lattice.montgomery.Zetas)
    (hzetas : ∀ (idx : Nat) (hidx : idx < 256),
      let zk := zetas.zetas.val[idx]'(by rw [zetas.zetas.property]; exact hidx)
      let zqk := zetas.zetas_qinv.val[idx]'(by rw [zetas.zetas_qinv.property]; exact hidx);
      -4190208 ≤ zk.val ∧ zk.val ≤ 4190208 ∧
      ((zk.val : Int) : MLDSA.Coeff) = vcvioZeta idx * R_ZMOD ∧
      zqk.bv = zk.bv * QINV_I32.bv)
    (B : Int) (hB : 0 ≤ B) (hB_max : B + Q_INT ≤ 2147483647)
    (f : Std.Array I32 256#usize) (hbd : i32ArrayBounded f B) :
    ∃ (f' : Std.Array I32 256#usize) (k' : Usize),
      fwdLayerFn lenU countU f zetas kU = ok (f', k') ∧
      k'.val = 2 ^ (s.val + 1) ∧
      i32ArrayBounded f' (B + Q_INT) ∧
      ∀ i : Fin 256, i32ArrayToCoeffs f' i = vcvioForwardStage s (i32ArrayToCoeffs f) i := by
  have h2len : ∃ sz : Usize, 2#usize * lenU = ok sz ∧ sz.val = 2 * lenU.val := by
    have hle128 : lenU.val ≤ 2 ^ 7 := by rw [hlenU]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hwp : 2#usize * lenU ⦃ r => r.val = 2 * lenU.val ⦄ := by step; scalar_tac
    exact of_wp hwp
  obtain ⟨sz, hsz, hsz_val⟩ := h2len
  have hsz_pos : sz.val ≠ 0 := by
    rw [hsz_val, hlenU]; positivity
  have hcem : core.slice.Slice.chunks_exact_mut (Array.to_slice f) sz =
      ok ({ slice := Array.to_slice f, chunk_size := sz.val, i := 0 }, fun cem => cem.slice) := by
    unfold core.slice.Slice.chunks_exact_mut
    simp [hsz_pos]
  obtain ⟨k_out, res, hres_len, hloop, hk_out, _, hpost⟩ :=
    fwdLayerLoop_spec s lenU hlenU zetas hzetas B hB hB_max (Array.to_slice f) (by simpa [Array.to_slice] using f.property) (fun j hj => by simpa [Array.to_slice] using hbd j hj)
      (2 ^ s.val) (fun cem1 => cem1) kU { slice := Array.to_slice f, chunk_size := sz.val, i := 0 } countU
      rfl hsz_val hcountU (le_refl _) (by simp) (by simp [hkU])
  let f' : Std.Array I32 256#usize := Array.from res.val hres_len
  refine ⟨f', k_out, ?_, hk_out, ?_, ?_⟩
  · unfold fwdLayerFn
    rw [montgomery_params_spec, bind_ok]
    simp only [lift, Array.to_slice_mut, bind_ok_prod]
    rw [hsz, bind_ok, hcem, bind_ok_prod]
    unfold Aeneas.Std.Mono.iter_take_mut
      core.iter.adapters.take.Take.Insts.CoreIterTraitsCollectIntoIterator.into_iter
    simp only [bind_ok_prod]
    rw [hloop, bind_ok_prod]
    dsimp only
    simp [Array.from_slice, hres_len, f']
  · intro j hj
    have hshape : 2 ^ s.val * (2 * lenU.val) = 256 := by
      rw [hlenU]
      have h1 : s.val < 8 := s.isLt
      have h2 : 2 ^ s.val * (2 * 2 ^ (7 - s.val)) = 2 ^ (s.val + 1 + (7 - s.val)) := by
        rw [← pow_succ', ← pow_add]; ring_nf
      have h3 : s.val + 1 + (7 - s.val) = 8 := by omega
      rw [h2, h3]; norm_num
    have h2l_pos : 0 < 2 * lenU.val := by rw [hlenU]; positivity
    set grp := j / (2 * lenU.val)
    set rem := j % (2 * lenU.val)
    have hgrp : grp < 2 ^ s.val := by
      rw [Nat.div_lt_iff_lt_mul h2l_pos, hshape]; exact hj
    have hrem : rem < 2 * lenU.val := Nat.mod_lt j h2l_pos
    have hj_eq : j = grp * (2 * lenU.val) + rem := by
      have hd := Nat.div_add_mod j (2 * lenU.val); change (2 * lenU.val) * grp + rem = j at hd; rw [Nat.mul_comm] at hd; omega
    by_cases hlt : rem < lenU.val
    · have hp := hpost grp hgrp rem hlt (by rw [Nat.sub_self]; exact Nat.zero_le _)
      have hidx : grp * (2 * lenU.val) + rem = j := hj_eq.symm
      have hget : f'.val[j]'(by rw [f'.property]; exact hj) = res.val[grp * (2 * lenU.val) + rem]'(by omega) := by simp [f', hidx]
      rw [hget]; exact ⟨hp.1, hp.2.1⟩
    · have hr : rem - lenU.val < lenU.val := by omega
      have hp := hpost grp hgrp (rem - lenU.val) hr (by rw [Nat.sub_self]; exact Nat.zero_le _)
      have hidx : grp * (2 * lenU.val) + lenU.val + (rem - lenU.val) = j := by omega
      have hget : f'.val[j]'(by rw [f'.property]; exact hj) = res.val[grp * (2 * lenU.val) + lenU.val + (rem - lenU.val)]'(by omega) := by simp [f', hidx]
      rw [hget]; exact ⟨hp.2.2.1, hp.2.2.2.1⟩
  · intro i
    have hshape : 2 ^ s.val * (2 * lenU.val) = 256 := by
      rw [hlenU]
      have h1 : s.val < 8 := s.isLt
      have h2 : 2 ^ s.val * (2 * 2 ^ (7 - s.val)) = 2 ^ (s.val + 1 + (7 - s.val)) := by
        rw [← pow_succ', ← pow_add]; ring_nf
      have h3 : s.val + 1 + (7 - s.val) = 8 := by omega
      rw [h2, h3]; norm_num
    have h2l_pos : 0 < 2 * lenU.val := by rw [hlenU]; positivity
    set grp := i.val / (2 * lenU.val)
    set rem := i.val % (2 * lenU.val)
    have hgrp : grp < 2 ^ s.val := by
      rw [Nat.div_lt_iff_lt_mul h2l_pos, hshape]; exact i.isLt
    have hrem : rem < 2 * lenU.val := Nat.mod_lt i.val h2l_pos
    have hi_eq : i.val = grp * (2 * lenU.val) + rem := by
      have hd := Nat.div_add_mod i.val (2 * lenU.val); change (2 * lenU.val) * grp + rem = i.val at hd; rw [Nat.mul_comm] at hd; omega
    by_cases hlt : rem < lenU.val
    · have hp := hpost grp hgrp rem hlt (by rw [Nat.sub_self]; exact Nat.zero_le _)
      have hfin : (⟨grp * (2 * lenU.val) + rem, by omega⟩ : Fin 256) = i := by ext; exact hi_eq.symm
      have heq := hp.2.2.2.2.1
      rw [hfin] at heq
      unfold i32ArrayToCoeffs; simpa [f', hi_eq] using heq
    · have hr : rem - lenU.val < lenU.val := by omega
      have hp := hpost grp hgrp (rem - lenU.val) hr (by rw [Nat.sub_self]; exact Nat.zero_le _)
      have hfin : (⟨grp * (2 * lenU.val) + lenU.val + (rem - lenU.val), by omega⟩ : Fin 256) = i := by
        ext; dsimp only; omega
      have heq := hp.2.2.2.2.2
      rw [hfin] at heq
      have hidx : grp * (2 * lenU.val) + lenU.val + (rem - lenU.val) = i.val := by omega
      unfold i32ArrayToCoeffs; simpa [f', hidx] using heq

-- ============================================================================
-- Post-NTT reduction loop (`ntt_loop`) and `module_lattice.montgomery.ntt`
-- ============================================================================

private theorem ntt_reduce_loop_spec :
    ∀ (rem : Nat)
      (iter : core.slice.iter.IterMut I32)
      (back : core.slice.iter.IterMut I32 → core.slice.iter.IterMut I32),
      (hlen : iter.slice.val.length = 256) →
      iter.i + rem = 256 →
      (∀ (j : Nat) (hj : j < 256), iter.i ≤ j →
        -20 * Q_INT ≤ (iter.slice.val[j]'(by omega)).val ∧
        (iter.slice.val[j]'(by omega)).val ≤ 20 * Q_INT) →
      ∃ (res : Slice I32) (hres_len : res.val.length = 256),
        module_lattice.montgomery.ntt_loop iter back = ok (back { iter with i := 256, slice := res }) ∧
        (∀ (j : Nat) (hj : j < 256), j < iter.i →
          res.val[j]'(by omega) = iter.slice.val[j]'(by omega)) ∧
        (∀ (j : Nat) (hj : j < 256), iter.i ≤ j →
          let x := iter.slice.val[j]'(by omega)
          let y := res.val[j]'(by omega);
          -Q_INT ≤ y.val ∧ y.val < Q_INT ∧
          ((y.val : Int) : MLDSA.Coeff) = ((x.val : Int) : MLDSA.Coeff)) := by
  intro rem
  induction rem with
  | zero =>
    intro iter back hlen hsum _
    have hge : ¬(iter.i < iter.slice.val.length) := by omega
    have hi256 : iter.i = 256 := by omega
    refine ⟨iter.slice, hlen, ?_, fun _ _ _ => rfl, fun j hj hle => by omega⟩
    unfold module_lattice.montgomery.ntt_loop
    apply loop_step_done
    dsimp only; unfold module_lattice.montgomery.ntt_loop.body
    unfold core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIterator.next
    simp only [iter_mut_next_none iter hge, bind_ok]
    congr 3; cases iter; simp at hi256; subst hi256; rfl
  | succ rem ih =>
    intro iter back hlen hsum hbd
    set idx := iter.i
    have hlt : iter.i < iter.slice.val.length := by omega
    set x := iter.slice.val[idx]'(by omega)
    have hxb := hbd idx (by omega) (le_refl _)
    have hxb' : -20 * Q_INT ≤ x.val ∧ x.val ≤ 20 * Q_INT := hxb
    obtain ⟨x1, hx1, hx1_lo, hx1_hi, hx1_eq⟩ := basefield_reduce_spec x (by unfold Q_INT at hxb'; omega)
    let iter1 : core.slice.iter.IterMut I32 := { iter with i := idx + 1 }
    let back1 : core.slice.iter.IterMut I32 → core.slice.iter.IterMut I32 :=
      fun (im : core.slice.iter.IterMut I32) => back { im with slice := im.slice.setAtNat idx x1 }
    obtain ⟨res1, hres1_len, hloop1, hpre1, hpost1⟩ :=
      ih iter1 back1 hlen (by dsimp [iter1]; omega)
        (fun j hj hge => hbd j hj (by dsimp [iter1] at hge; omega))
    let res : Slice I32 := res1.setAtNat idx x1
    refine ⟨res, by simp [res, Slice.setAtNat, hres1_len], ?_, ?_, ?_⟩
    · unfold module_lattice.montgomery.ntt_loop
      apply loop_step_cont (a' := (iter1, back1))
      · dsimp only; unfold module_lattice.montgomery.ntt_loop.body
        unfold core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIterator.next
        rw [iter_mut_next_some iter hlt, bind_ok]; dsimp only
        calc _ = (do let x1 ← _; ok (cont (iter1, fun (im : core.slice.iter.IterMut I32) => back { im with slice := im.slice.setAtNat idx x1 }))) := rfl
          _ = _ := by rw [hx1, bind_tc_ok]
      · exact hloop1
    · intro j hj hltj
      have hne : j ≠ idx := by omega
      have h1 : res.val[j]'(by simp [res, Slice.setAtNat, hres1_len, hj]) = res1.val[j]'(by omega) := by
        simp [res, Slice.setAtNat, List.getElem_set_ne (Ne.symm hne)]
      rw [h1]; exact hpre1 j hj (by dsimp [iter1]; omega)
    · intro j hj hge
      by_cases hjeq : j = idx
      · subst hjeq
        have h1 : res.val[idx]'(by simp [res, Slice.setAtNat, hres1_len, hj]) = x1 := by
          simp [res, Slice.setAtNat, hres1_len, hj]
        dsimp only; rw [h1]
        exact ⟨by unfold Q_INT; omega, by unfold Q_INT; omega, hx1_eq⟩
      · have hne : j ≠ idx := hjeq
        have h1 : res.val[j]'(by simp [res, Slice.setAtNat, hres1_len, hj]) = res1.val[j]'(by omega) := by
          simp [res, Slice.setAtNat, List.getElem_set_ne (Ne.symm hne)]
        dsimp only; rw [h1]; exact hpost1 j hj (by dsimp [iter1]; omega)

/-- **Portable Forward NTT Refinement**:
`module_lattice.montgomery.ntt input z` succeeds on any canonical 256-element polynomial
`input` (with `ml_dsa.ntt.ZETAS`), returns canonical coefficients `< q`, and refines
`MLDSA.Concrete.ntt`. -/
theorem montgomery_ntt_spec (input : Std.Array module_lattice.algebra.Elem 256#usize)
    (hcan : elemArrayCanonical input) :
    ∃ out : Std.Array module_lattice.algebra.Elem 256#usize,
      (do let z ← ml_dsa.ntt.ZETAS; module_lattice.montgomery.ntt input z) = ok out ∧
      elemArrayCanonical out ∧
      ∀ i : Fin 256, elemArrayToCoeffs out i =
        (MLDSA.Concrete.ntt (Vector.ofFn (elemArrayToCoeffs input))).coeffs.get i := by
  obtain ⟨z, hz, hzq, _, _, hz_spec⟩ := ml_dsa_ntt_zetas_spec
  rw [hz, bind_ok]
  unfold module_lattice.montgomery.ntt
  rw [montgomery_params_spec, bind_ok]
  have hpeq : Aeneas.Std.Mono.partial_eq_eq z.q 8380417#i32 = ok true := by
    rw [hzq]; rfl
  rw [hpeq, bind_ok]; dsimp only
  obtain ⟨f0, hf0, hbd0, hc0⟩ := array_from_fn_elem_spec input hcan
  rw [hf0, bind_ok]
  have h0_eq : module_lattice.montgomery.ntt_layer = fwdLayerFn 128#usize 1#usize := rfl
  have h1_eq : module_lattice.montgomery.ntt_layer_1 = fwdLayerFn 64#usize 2#usize := rfl
  have h2_eq : module_lattice.montgomery.ntt_layer_2 = fwdLayerFn 32#usize 4#usize := rfl
  have h3_eq : module_lattice.montgomery.ntt_layer_3 = fwdLayerFn 16#usize 8#usize := rfl
  have h4_eq : module_lattice.montgomery.ntt_layer_4 = fwdLayerFn 8#usize 16#usize := rfl
  have h5_eq : module_lattice.montgomery.ntt_layer_5 = fwdLayerFn 4#usize 32#usize := rfl
  have h6_eq : module_lattice.montgomery.ntt_layer_6 = fwdLayerFn 2#usize 64#usize := rfl
  have h7_eq : module_lattice.montgomery.ntt_layer_7 = fwdLayerFn 1#usize 128#usize := rfl
  obtain ⟨f1, k1, hL0, hk1, hbd1, hc1⟩ := fwdLayerFn_spec 0 128#usize 1#usize 1#usize rfl rfl rfl z hz_spec
    Q_INT (by unfold Q_INT; omega) (by unfold Q_INT; omega) f0 hbd0
  obtain ⟨f2, k2, hL1, hk2, hbd2, hc2⟩ := fwdLayerFn_spec 1 64#usize 2#usize k1 rfl rfl hk1 z hz_spec
    (Q_INT + Q_INT) (by unfold Q_INT; omega) (by unfold Q_INT; omega) f1 hbd1
  obtain ⟨f3, k3, hL2, hk3, hbd3, hc3⟩ := fwdLayerFn_spec 2 32#usize 4#usize k2 rfl rfl hk2 z hz_spec
    (Q_INT + Q_INT + Q_INT) (by unfold Q_INT; omega) (by unfold Q_INT; omega) f2 hbd2
  obtain ⟨f4, k4, hL3, hk4, hbd4, hc4⟩ := fwdLayerFn_spec 3 16#usize 8#usize k3 rfl rfl hk3 z hz_spec
    (Q_INT + Q_INT + Q_INT + Q_INT) (by unfold Q_INT; omega) (by unfold Q_INT; omega) f3 hbd3
  obtain ⟨f5, k5, hL4, hk5, hbd5, hc5⟩ := fwdLayerFn_spec 4 8#usize 16#usize k4 rfl rfl hk4 z hz_spec
    (Q_INT + Q_INT + Q_INT + Q_INT + Q_INT) (by unfold Q_INT; omega) (by unfold Q_INT; omega) f4 hbd4
  obtain ⟨f6, k6, hL5, hk6, hbd6, hc6⟩ := fwdLayerFn_spec 5 4#usize 32#usize k5 rfl rfl hk5 z hz_spec
    (Q_INT + Q_INT + Q_INT + Q_INT + Q_INT + Q_INT) (by unfold Q_INT; omega) (by unfold Q_INT; omega) f5 hbd5
  obtain ⟨f7, k7, hL6, hk7, hbd7, hc7⟩ := fwdLayerFn_spec 6 2#usize 64#usize k6 rfl rfl hk6 z hz_spec
    (Q_INT + Q_INT + Q_INT + Q_INT + Q_INT + Q_INT + Q_INT) (by unfold Q_INT; omega) (by unfold Q_INT; omega) f6 hbd6
  obtain ⟨f8, k8, hL7, hk8, hbd8, hc8⟩ := fwdLayerFn_spec 7 1#usize 128#usize k7 rfl rfl hk7 z hz_spec
    (Q_INT + Q_INT + Q_INT + Q_INT + Q_INT + Q_INT + Q_INT + Q_INT) (by unfold Q_INT; omega) (by unfold Q_INT; omega) f7 hbd7
  rw [h0_eq, hL0, bind_ok_prod, h1_eq, hL1, bind_ok_prod, h2_eq, hL2, bind_ok_prod,
    h3_eq, hL3, bind_ok_prod, h4_eq, hL4, bind_ok_prod, h5_eq, hL5, bind_ok_prod,
    h6_eq, hL6, bind_ok_prod]
  simp only [↓reduceIte]
  rw [h7_eq, hL7, bind_ok_prod]
  have hk8_eq : k8 = 256#usize := UScalar.eq_of_val_eq hk8
  simp only [hk8_eq, decide_true, massert, ↓reduceIte, bind_ok]
  unfold MutArrayI32256.Insts.CoreIterTraitsCollectIntoIterator.into_iter
  rw [bind_ok_prod]
  obtain ⟨res, hres_len, hred, _, hres_post⟩ := ntt_reduce_loop_spec 256
    { slice := Array.to_slice f8, i := 0 } (fun im => im) (by simpa [Array.to_slice] using f8.property) (by simp)
    (fun j hj _ => by
      have hb := hbd8 j hj; simp only [Array.to_slice, Slice.from_val]; unfold Q_INT at hb ⊢; omega)
  rw [hred, bind_ok]; dsimp only
  simp only [hres_len, ↓reduceDIte]
  let f9 : Std.Array I32 256#usize := Array.from res.val hres_len
  obtain ⟨out, hout, hout_spec⟩ := canonicalize_spec f9 (fun j hj => by
    have hp := hres_post j hj (Nat.zero_le _)
    unfold Q_INT at hp; simpa [f9] using ⟨hp.1, hp.2.1⟩)
  refine ⟨out, hout, fun j hj => (hout_spec j hj).1, fun i => ?_⟩
  have h1 := (hout_spec i.val i.isLt).2
  have h2 := (hres_post i.val i.isLt (Nat.zero_le _)).2.2
  change ((out.val[i.val]'(by rw [out.property]; exact i.isLt)).val : MLDSA.Coeff) = _
  rw [h1]
  have hf9_i : (f9.val[i.val]'(by rw [f9.property]; exact i.isLt)) = res.val[i.val]'(by omega) := by simp [f9]
  rw [hf9_i, h2]
  dsimp only; simp only [Array.to_slice, Slice.from_val]; change i32ArrayToCoeffs f8 i = _
  erw [vcvioNtt_eq_stages]
  have hstep : ∀ (a b : Fin 256 → MLDSA.Coeff) (s : Fin 8),
      (∀ j, a j = b j) → ∀ j, vcvioForwardStage s a j = vcvioForwardStage s b j := by
    intro a b s h j; congr 1; funext x; exact h x
  have hc0' : ∀ j : Fin 256, i32ArrayToCoeffs f0 j = (Vector.ofFn (elemArrayToCoeffs input)).get j := by
    intro j; simp [hc0]
  rw [hc8, hstep _ _ 7 hc7, hstep _ _ 7 (hstep _ _ 6 hc6),
    hstep _ _ 7 (hstep _ _ 6 (hstep _ _ 5 hc5)),
    hstep _ _ 7 (hstep _ _ 6 (hstep _ _ 5 (hstep _ _ 4 hc4))),
    hstep _ _ 7 (hstep _ _ 6 (hstep _ _ 5 (hstep _ _ 4 (hstep _ _ 3 hc3)))),
    hstep _ _ 7 (hstep _ _ 6 (hstep _ _ 5 (hstep _ _ 4 (hstep _ _ 3 (hstep _ _ 2 hc2))))),
    hstep _ _ 7 (hstep _ _ 6 (hstep _ _ 5 (hstep _ _ 4 (hstep _ _ 3 (hstep _ _ 2 (hstep _ _ 1 hc1)))))),
    hstep _ _ 7 (hstep _ _ 6 (hstep _ _ 5 (hstep _ _ 4 (hstep _ _ 3 (hstep _ _ 2 (hstep _ _ 1 (hstep _ _ 0 hc0')))))))]
  rfl

-- ============================================================================
-- Generic Inverse Inner Loop and Inverse Layer (all 8 stages)
-- ============================================================================

private theorem inv_inner_loop_spec
    (zeta zeta_qinv : I32)
    (hz_lo : -4190208 ≤ zeta.val) (hz_hi : zeta.val ≤ 4190208)
    (hz_qinv : zeta_qinv.bv = zeta.bv * QINV_I32.bv)
    (t : core.iter.adapters.take.Take (core.slice.iter.ChunksExactMut I32))
    (len : Nat) :
    ∀ (rem : Nat)
      (back : Slice I32 → core.iter.adapters.take.Take (core.slice.iter.ChunksExactMut I32) →
        core.slice.iter.ChunksExactMut I32)
      (iter : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32))
      (back1 back2 : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32) →
        core.slice.iter.IterMut I32)
      (hlen1 : iter.fst.slice.val.length = len)
      (hlen2 : iter.snd.slice.val.length = len),
      iter.fst.i = iter.snd.i →
      iter.fst.i + rem = len →
      (∀ (j : Nat) (hj : j < len), iter.fst.i ≤ j →
        -Q_INT ≤ (iter.fst.slice.val[j]'(by omega)).val ∧ (iter.fst.slice.val[j]'(by omega)).val ≤ Q_INT ∧
        -Q_INT ≤ (iter.snd.slice.val[j]'(by omega)).val ∧ (iter.snd.slice.val[j]'(by omega)).val ≤ Q_INT) →
      ∃ (z2 : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32))
        (b1_out b2_out : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32) →
          core.slice.iter.IterMut I32)
        (b_out : Slice I32 → core.slice.iter.ChunksExactMut I32 → core.slice.iter.ChunksExactMut I32),
        module_lattice.montgomery.ntt_inverse_layer_7_loop0_loop0 back back1 back2 8380417#i32 t zeta zeta_qinv iter =
          ok (t.iter, t.n, z2, b_out, b1_out, b2_out) ∧
        (∀ s cem, b_out s cem = back s { t with iter := cem }) ∧
        z2.fst.slice.val.length = len ∧
        z2.snd.slice.val.length = len ∧
        (∃ (lo_res hi_res : Slice I32) (hlo_len : lo_res.val.length = len) (hhi_len : hi_res.val.length = len),
          (b1_out z2 = back1 { iter with fst := { z2.fst with slice := lo_res } }) ∧
          (b2_out z2 = back2 { iter with snd := { z2.snd with slice := hi_res } }) ∧
          (∀ (j : Nat) (hj : j < len), j < iter.fst.i →
            lo_res.val[j]'(by omega) = iter.fst.slice.val[j]'(by omega) ∧
            hi_res.val[j]'(by omega) = iter.snd.slice.val[j]'(by omega)) ∧
          (∀ (j : Nat) (hj : j < len), iter.fst.i ≤ j →
            let a := iter.fst.slice.val[j]'(by omega)
            let b := iter.snd.slice.val[j]'(by omega)
            let a' := lo_res.val[j]'(by omega)
            let b' := hi_res.val[j]'(by omega);
            -Q_INT ≤ a'.val ∧ a'.val ≤ Q_INT ∧
            -Q_INT ≤ b'.val ∧ b'.val ≤ Q_INT ∧
            ((a'.val : Int) : MLDSA.Coeff) = ((a.val : Int) : MLDSA.Coeff) + ((b.val : Int) : MLDSA.Coeff) ∧
            ((b'.val : Int) : MLDSA.Coeff) = (((b.val : Int) : MLDSA.Coeff) - ((a.val : Int) : MLDSA.Coeff)) *
              ((zeta.val : Int) : MLDSA.Coeff) * R_ZMOD⁻¹)) := by
  intro rem
  induction rem with
  | zero =>
    intro back iter back1 back2 hlen1 hlen2 hi hsum _
    have hge1 : ¬(iter.fst.i < iter.fst.slice.val.length) := by omega
    have hge2 : ¬(iter.snd.i < iter.snd.slice.val.length) := by omega
    have hnext : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next iter =
        ok (none, iter, fun z' _ => z', fun z' _ => z') := by
      unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next
      unfold core.slice.iter.IteratorIterMut.next
      simp [hge1, hge2, bind_ok]
    refine ⟨iter, fun (z : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32)) => back1 { iter with fst := z.fst }, fun (z : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32)) => back2 { iter with snd := z.snd },
      fun s cem => back s { t with iter := cem }, ?_, fun _ _ => rfl, hlen1, hlen2,
      ⟨iter.fst.slice, iter.snd.slice, hlen1, hlen2, rfl, rfl,
        fun j hj _ => ⟨rfl, rfl⟩, fun j hj hge => by omega⟩⟩
    unfold module_lattice.montgomery.ntt_inverse_layer_7_loop0_loop0
    apply loop_step_done
    dsimp only; unfold module_lattice.montgomery.ntt_inverse_layer_7_loop0_loop0.body
    rw [hnext, bind_ok_prod4]
  | succ rem ih =>
    intro back iter back1 back2 hlen1 hlen2 hi hsum hbd
    set idx := iter.fst.i
    have hlt1 : iter.fst.i < iter.fst.slice.val.length := by omega
    have hlt2 : iter.snd.i < iter.snd.slice.val.length := by omega
    set a := iter.fst.slice.val[idx]'(by omega)
    set b := iter.snd.slice.val[idx]'(by omega)
    have hab := hbd idx (by omega) (le_refl _)
    have hab' : -Q_INT ≤ a.val ∧ a.val ≤ Q_INT ∧ -Q_INT ≤ b.val ∧ b.val ≤ Q_INT := hab
    obtain ⟨s_ab, hs_ab, hs_ab_val⟩ := i32_add_ok a b (by unfold Q_INT at hab'; omega) (by unfold Q_INT at hab'; omega)
    obtain ⟨a1, ha1, ha1_lo, ha1_hi, ha1_eq⟩ := basefield_reduce_spec s_ab (by unfold Q_INT at hab'; omega)
    obtain ⟨d_ba, hd_ba, hd_ba_val⟩ := i32_sub_ok b a (by unfold Q_INT at hab'; omega) (by unfold Q_INT at hab'; omega)
    obtain ⟨b1, hb1, hb1_lo, hb1_hi, hb1_eq⟩ := fqmul_lane_inv_spec d_ba zeta zeta_qinv hz_qinv ⟨hz_lo, hz_hi⟩
    let iter1 : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32) :=
      { fst := { iter.fst with i := iter.fst.i + 1 }, snd := { iter.snd with i := iter.snd.i + 1 } }
    let back_next : Slice I32 → core.iter.adapters.take.Take (core.slice.iter.ChunksExactMut I32) →
        core.slice.iter.ChunksExactMut I32 :=
      fun s t2 => let ⟨cem, _⟩ := t2; back s { t with iter := cem }
    let back1_next : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32) →
        core.slice.iter.IterMut I32 :=
      fun (z : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32)) => back1 { iter with fst := { z.fst with slice := z.fst.slice.setAtNat iter.fst.i a1 } }
    let back2_next : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32) →
        core.slice.iter.IterMut I32 :=
      fun (z : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32)) => back2 { iter with snd := { z.snd with slice := z.snd.slice.setAtNat iter.snd.i b1 } }
    have hnext := zip_next_some iter hlt1 hlt2
    have hb_idx_eq : iter.snd.slice.val[iter.snd.i]'hlt2 = b := by congr 1; exact hi.symm
    rw [hb_idx_eq] at hnext
    obtain ⟨z2, b1_out, b2_out, b_out, hloop, hb_out, hz2_1, hz2_2,
      ⟨lo_res, hi_res, hlo_len, hhi_len, hb1_out_eq, hb2_out_eq, hpre, hpost⟩⟩ :=
      ih back_next iter1 back1_next back2_next hlen1 hlen2 (by dsimp [iter1]; omega) (by dsimp [iter1]; omega)
        (fun j hj hge => hbd j hj (by dsimp [iter1] at hge; omega))
    let lo_res' : Slice I32 := lo_res.setAtNat idx a1
    let hi_res' : Slice I32 := hi_res.setAtNat idx b1
    refine ⟨z2, b1_out, b2_out, b_out, ?_, ?_, hz2_1, hz2_2, ⟨lo_res', hi_res', ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · unfold module_lattice.montgomery.ntt_inverse_layer_7_loop0_loop0
      apply loop_step_cont (a' := (back_next, back1_next, back2_next, iter1))
      · dsimp only; unfold module_lattice.montgomery.ntt_inverse_layer_7_loop0_loop0.body
        rw [hnext, bind_ok_prod4]; dsimp only
        unfold I32.Insts.CoreOpsArithAddI32.add I32.Insts.CoreOpsArithSubI32.sub
        calc _ = (do let i ← a + b; let a1 ← ml_dsa.algebra.BaseField.Insts.Module_latticeMontgomeryMontgomeryField.reduce i; let i1 ← b - a; let b1 ← I32.Insts.Module_latticeMontgomeryLane.fqmul i1 zeta zeta_qinv 8380417#i32; ok (cont (back_next, fun (z : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32)) => back1 { iter with fst := { z.fst with slice := z.fst.slice.setAtNat iter.fst.i a1 } }, fun (z : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32)) => back2 { iter with snd := { z.snd with slice := z.snd.slice.setAtNat iter.snd.i b1 } }, iter1))) := rfl
          _ = _ := by rw [hs_ab, bind_tc_ok, ha1, bind_tc_ok, hd_ba, bind_tc_ok, hb1, bind_tc_ok]
      · exact hloop
    · intro s cem; exact hb_out s cem
    · simp [lo_res', Slice.setAtNat, hlo_len]
    · simp [hi_res', Slice.setAtNat, hhi_len]
    · exact hb1_out_eq
    · rw [hb2_out_eq]; dsimp [back2_next, hi_res']; rw [← hi]
    · intro j hj hlt
      have hne : j ≠ idx := by omega
      have h1 : lo_res'.val[j]'(by simp [lo_res', Slice.setAtNat, hlo_len, hj]) = lo_res.val[j]'(by omega) := by
        simp [lo_res', Slice.setAtNat, List.getElem_set_ne (Ne.symm hne)]
      have h2 : hi_res'.val[j]'(by simp [hi_res', Slice.setAtNat, hhi_len, hj]) = hi_res.val[j]'(by omega) := by
        simp [hi_res', Slice.setAtNat, List.getElem_set_ne (Ne.symm hne)]
      rw [h1, h2]; exact hpre j hj (by dsimp [iter1]; omega)
    · intro j hj hge
      by_cases hjeq : j = idx
      · subst hjeq
        have h1 : lo_res'.val[idx]'(by simp [lo_res', Slice.setAtNat, hlo_len, hj]) = a1 := by
          simp [lo_res', Slice.setAtNat, hlo_len, hj]
        have h2 : hi_res'.val[idx]'(by simp [hi_res', Slice.setAtNat, hhi_len, hj]) = b1 := by
          simp [hi_res', Slice.setAtNat, hhi_len, hj]
        dsimp only; rw [h1, h2]
        refine ⟨by unfold Q_INT; omega, by unfold Q_INT; omega,
          by unfold Q_INT; omega, by unfold Q_INT; omega, ?_, ?_⟩
        · rw [ha1_eq, hs_ab_val]; push_cast; rfl
        · rw [hb1_eq, hd_ba_val]; push_cast; rfl
      · have hne : j ≠ idx := hjeq
        have h1 : lo_res'.val[j]'(by simp [lo_res', Slice.setAtNat, hlo_len, hj]) = lo_res.val[j]'(by omega) := by
          simp [lo_res', Slice.setAtNat, List.getElem_set_ne (Ne.symm hne)]
        have h2 : hi_res'.val[j]'(by simp [hi_res', Slice.setAtNat, hhi_len, hj]) = hi_res.val[j]'(by omega) := by
          simp [hi_res', Slice.setAtNat, List.getElem_set_ne (Ne.symm hne)]
        dsimp only; rw [h1, h2]; exact hpost j hj (by dsimp [iter1]; omega)

private def invLayerBody (lenU : Usize)
    (zetas : module_lattice.montgomery.Zetas) (q : I32)
    (back : core.slice.iter.ChunksExactMut I32 → core.slice.iter.ChunksExactMut I32)
    (k : Usize) (cem : core.slice.iter.ChunksExactMut I32) (i : Usize) := do
  let (o, t, next_back) ←
    core.iter.adapters.take.Take.Insts.CoreIterTraitsIteratorIterator.next { iter := cem, n := i }
  match o with
  | none => ok (done (k, back (next_back t none).iter))
  | some block =>
    let zeta ← Array.index_usize zetas.zetas k
    let zeta_qinv ← Array.index_usize zetas.zetas_qinv k
    let k1 ← k - 1#usize
    let ((lo, hi), split_at_mut_back) ← core.slice.Slice.split_at_mut block lenU
    let (im, iter_mut_back) ← core.slice.Slice.iter_mut lo
    let (im1, iter_mut_back1) ← core.slice.Slice.iter_mut hi
    let (z, iter_zip_mut_back, iter_zip_mut_back1) ← Aeneas.Std.Mono.iter_zip_mut im im1
    let (z1, into_iter_back, into_iter_back1) ←
      core.iter.adapters.zip.Zip.Insts.CoreIterTraitsCollectIntoIterator.into_iter z
    let (cem1, i1, z2, back1, back2, back3) ←
      module_lattice.montgomery.ntt_inverse_layer_7_loop0_loop0
        (fun s t1 => (next_back t1 (some s)).iter)
        (fun z3 => let ⟨im2, _⟩ := z3; im2) (fun z3 => let ⟨_, im2⟩ := z3; im2)
        q t zeta zeta_qinv z1
    ok (cont
      (fun cem2 =>
        let im2 := back3 z2
        let im3 := back2 z2
        let (_, im4) := iter_zip_mut_back1 { z with snd := (into_iter_back1 { z1 with snd := im2 }).snd }
        let (im5, _) := iter_zip_mut_back { z with fst := (into_iter_back { z1 with fst := im3 }).fst }
        let s := iter_mut_back1 im4
        let s1 := iter_mut_back im5
        let s2 := split_at_mut_back (s1, s)
        let cem3 := back1 s2 cem2
        back cem3, k1, cem1, i1))

private def invLayerFn (lenU countU : Usize)
    (f : Std.Array I32 256#usize) (zetas : module_lattice.montgomery.Zetas) (k : Usize) :
    Result ((Std.Array I32 256#usize) × Usize) := do
  let p ← module_lattice.montgomery.params
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut f)
  let i ← 2#usize * lenU
  let (cem, chunks_exact_mut_back) ← core.slice.Slice.chunks_exact_mut s i
  let (t, iter_take_mut_back) ← Aeneas.Std.Mono.iter_take_mut cem countU
  let (t1, into_iter_back) ←
    core.iter.adapters.take.Take.Insts.CoreIterTraitsCollectIntoIterator.into_iter t
  let (k1, back) ←
    loop (fun (st : (core.slice.iter.ChunksExactMut I32 → core.slice.iter.ChunksExactMut I32) × Usize × core.slice.iter.ChunksExactMut I32 × Usize) => let (b1, k1, c1, i1) := st; invLayerBody lenU zetas p.q b1 k1 c1 i1)
      (fun cem1 => cem1, k, t1.iter, t1.n)
  let cem1 := iter_take_mut_back { t with iter := (into_iter_back { t1 with iter := back }).iter }
  let s1 := chunks_exact_mut_back cem1
  let f1 := to_slice_mut_back s1
  ok (f1, k1)

private theorem invLayerLoop_spec (s : Fin 8) (lenU : Usize)
    (hlenU : lenU.val = 2 ^ (7 - s.val))
    (zetas : module_lattice.montgomery.Zetas)
    (hzetas : ∀ (idx : Nat) (hidx : idx < 256),
      let zk := zetas.zetas.val[idx]'(by rw [zetas.zetas.property]; exact hidx)
      let zqk := zetas.zetas_qinv.val[idx]'(by rw [zetas.zetas_qinv.property]; exact hidx);
      -4190208 ≤ zk.val ∧ zk.val ≤ 4190208 ∧
      ((zk.val : Int) : MLDSA.Coeff) = vcvioZeta idx * R_ZMOD ∧
      zqk.bv = zk.bv * QINV_I32.bv)
    (f0 : Slice I32) (hf0_len : f0.val.length = 256)
    (hf0_bd : ∀ (j : Nat) (hj : j < 256),
      -Q_INT ≤ (f0.val[j]'(by omega)).val ∧ (f0.val[j]'(by omega)).val ≤ Q_INT) :
    ∀ (rem : Nat)
      (back : core.slice.iter.ChunksExactMut I32 → core.slice.iter.ChunksExactMut I32)
      (k : Usize) (cem : core.slice.iter.ChunksExactMut I32) (cnt : Usize),
      cem.slice = f0 →
      cem.chunk_size = 2 * lenU.val →
      cnt.val = rem →
      rem ≤ 2 ^ s.val →
      cem.i = (2 ^ s.val - rem) * (2 * lenU.val) →
      k.val = 2 ^ (s.val + 1) - 1 - (2 ^ s.val - rem) →
      ∃ (k_out : Usize) (res : Slice I32) (hres_len : res.val.length = 256),
        loop (fun (b1, k1, c1, i1) => invLayerBody lenU zetas 8380417#i32 b1 k1 c1 i1)
          (back, k, cem, cnt) = ok (k_out, back { cem with i := 256, slice := res }) ∧
        k_out.val = 2 ^ s.val - 1 ∧
        (∀ (j : Nat) (hj : j < 256), j < (2 ^ s.val - rem) * (2 * lenU.val) →
          res.val[j]'(by omega) = f0.val[j]'(by omega)) ∧
        (∀ (grp : Nat) (hgrp : grp < 2 ^ s.val) (r : Nat) (hr : r < lenU.val),
          2 ^ s.val - rem ≤ grp →
          let i1 := grp * (2 * lenU.val) + r
          let i2 := grp * (2 * lenU.val) + lenU.val + r
          have hi1 : i1 < 256 := by
            have hst := (stage_idx_lt_256 s grp hgrp r (by omega)).1; rw [← hlenU] at hst; omega
          have hi2 : i2 < 256 := by
            have hst := (stage_idx_lt_256 s grp hgrp r (by omega)).2; rw [← hlenU] at hst; omega
          let v1 := res.val[i1]'(by omega)
          let v2 := res.val[i2]'(by omega);
          -Q_INT ≤ v1.val ∧ v1.val ≤ Q_INT ∧
          -Q_INT ≤ v2.val ∧ v2.val ≤ Q_INT ∧
          ((v1.val : Int) : MLDSA.Coeff) =
            vcvioInverseStage s (fun idx => ((f0.val[idx.val]'(by omega)).val : MLDSA.Coeff)) ⟨i1, hi1⟩ ∧
          ((v2.val : Int) : MLDSA.Coeff) =
            vcvioInverseStage s (fun idx => ((f0.val[idx.val]'(by omega)).val : MLDSA.Coeff)) ⟨i2, hi2⟩) := by
  have hshape : 2 ^ s.val * (2 * lenU.val) = 256 := by
    rw [hlenU]
    have h1 : s.val < 8 := s.isLt
    have h2 : 2 ^ s.val * (2 * 2 ^ (7 - s.val)) = 2 ^ (s.val + 1 + (7 - s.val)) := by
      rw [← pow_succ', ← pow_add]; ring_nf
    have h3 : s.val + 1 + (7 - s.val) = 8 := by omega
    rw [h2, h3]; norm_num
  intro rem
  induction rem with
  | zero =>
    intro back k cem cnt hslice hcs hcnt _ hci hk
    have hcnt0 : cnt.val = 0 := hcnt
    have hci256 : cem.i = 256 := by
      have hg : 2 ^ s.val - 0 = 2 ^ s.val := by omega
      rw [hg] at hci; rw [hci, hshape]
    have hnext : core.iter.adapters.take.Take.Insts.CoreIterTraitsIteratorIterator.next { iter := cem, n := cnt } =
        ok (none, { iter := cem, n := cnt }, fun t' _ => t') := by
      unfold core.iter.adapters.take.Take.Insts.CoreIterTraitsIteratorIterator.next
      simp [hcnt0]
    refine ⟨k, f0, hf0_len, ?_, by rw [hk, pow_succ]; omega, fun j hj _ => rfl,
      fun grp hgrp _ _ hge => by omega⟩
    apply loop_step_done
    dsimp only; unfold invLayerBody
    rw [hnext, bind_tc_ok]; dsimp only
    congr 3; cases cem; simp at hslice hci256; subst hslice; subst hci256; rfl
  | succ rem ih =>
    intro back k cem cnt hslice hcs hcnt hrem hci hk
    set g := 2 ^ s.val - (rem + 1)
    have hg_lt : g < 2 ^ s.val := by omega
    have hg1_le : (g + 1) * (2 * lenU.val) ≤ 256 := by
      have := Nat.mul_le_mul_right (2 * lenU.val) hg_lt; rw [hshape] at this; exact this
    have hmul_eq : (g + 1) * (2 * lenU.val) = g * (2 * lenU.val) + 2 * lenU.val := by ring
    have hcnt_ne : cnt.val ≠ 0 := by omega
    have hstart : cem.i = g * (2 * lenU.val) := hci
    have hstop_le : cem.i + cem.chunk_size ≤ cem.slice.val.length := by
      rw [hstart, hcs, hslice, hf0_len]
      have h1 : (g + 1) * (2 * lenU.val) ≤ 2 ^ s.val * (2 * lenU.val) :=
        Nat.mul_le_mul_right _ hg_lt
      rw [Nat.add_mul, one_mul] at h1; omega
    let blockList := (f0.val.drop (g * (2 * lenU.val))).take (2 * lenU.val)
    have hblock_len : blockList.length = 2 * lenU.val := by
      simp only [blockList, List.length_take, List.length_drop, hf0_len]
      have h1 : (g + 1) * (2 * lenU.val) ≤ 256 := by
        have := Nat.mul_le_mul_right (2 * lenU.val) hg_lt; rw [hshape] at this; exact this
      rw [Nat.add_mul, one_mul] at h1; omega
    let block : Slice I32 := Slice.from blockList (by
      have : blockList.length ≤ f0.val.length := by simp [blockList]
      exact Nat.le_trans this f0.property)
    let cem1 : core.slice.iter.ChunksExactMut I32 := { cem with i := (g + 1) * (2 * lenU.val) }
    let cnt1 : Usize := ⟨BitVec.ofNat System.Platform.numBits rem⟩
    have hcnt1_val : cnt1.val = rem := by
      change (BitVec.ofNat System.Platform.numBits rem).toNat = rem
      rw [BitVec.toNat_ofNat]
      have h2 : rem < 2 ^ System.Platform.numBits := by
        have hlt : rem < 256 := by
          have : 2 ^ s.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide : 0 < 2) (by have := s.isLt; omega)
          omega
        have := numBits_ge_32
        have : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by decide : 0 < 2) this
        omega
      exact Nat.mod_eq_of_lt h2
    have htake_next : core.iter.adapters.take.Take.Insts.CoreIterTraitsIteratorIterator.next { iter := cem, n := cnt } =
        ok (some block, { iter := cem1, n := cnt1 },
          fun t' o => match o with
            | none => t'
            | some s' =>
              let cur := t'.iter.slice.val
              let updated := cur.take (g * (2 * lenU.val)) ++ s'.val ++ cur.drop ((g + 1) * (2 * lenU.val))
              if hlen : updated.length ≤ Usize.max then
                { t' with iter := { t'.iter with slice := Slice.from updated hlen } }
              else t') := by
      have hstop_eq : g * (2 * lenU.val) + cem.chunk_size = (g + 1) * (2 * lenU.val) := by rw [hcs]; ring
      have hstop_le' : (g + 1) * (2 * lenU.val) ≤ cem.slice.val.length := by rw [← hstop_eq, ← hstart]; exact hstop_le
      have h := take_chunks_next_some cem cnt rem (g * (2 * lenU.val)) ((g + 1) * (2 * lenU.val)) hcnt hstart hstop_eq hstop_le'
      simpa [block, blockList, hslice, hcs, cem1, cnt1] using h
    have hk_lt : k.val < 256 := by
      have h1 : 2 ^ (s.val + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) (by have := s.isLt; omega)
      omega
    have hk_pos : 1 ≤ k.val := by
      have h1 : 2 ^ (s.val + 1) = 2 * 2 ^ s.val := by rw [pow_succ]; ring
      omega
    have hzeta_idx := array_idx_ok zetas.zetas k hk_lt
    have hzqi_idx := array_idx_ok zetas.zetas_qinv k hk_lt
    obtain ⟨k1, hk1, hk1_val⟩ := usize_sub1_ok k hk_pos
    have hlen_le_blk : lenU.val ≤ block.val.length := by simp [block, hblock_len]; omega
    let lo : Slice I32 := Slice.from (block.val.take lenU.val) (by
      have h1 : (block.val.take lenU.val).length ≤ block.val.length := by simp
      exact Nat.le_trans h1 block.property)
    let hi : Slice I32 := Slice.from (block.val.drop lenU.val) (by
      have h1 : (block.val.drop lenU.val).length ≤ block.val.length := by simp
      exact Nat.le_trans h1 block.property)
    have hlo_len : lo.val.length = lenU.val := by simp [lo, block, hblock_len]; omega
    have hhi_len : hi.val.length = lenU.val := by simp [hi, block, hblock_len]; omega
    have hsplit := split_at_mut_eq block lenU hlen_le_blk
    set zk := zetas.zetas.val[k.val]'(by rw [zetas.zetas.property]; exact hk_lt)
    set zqk := zetas.zetas_qinv.val[k.val]'(by rw [zetas.zetas_qinv.property]; exact hk_lt)
    have hzk := hzetas k.val hk_lt
    let zInit : core.iter.adapters.zip.Zip (core.slice.iter.IterMut I32) (core.slice.iter.IterMut I32) :=
      { fst := { slice := lo, i := 0 }, snd := { slice := hi, i := 0 } }
    have hlo_get : ∀ (r : Nat) (hr : r < lenU.val),
        lo.val[r]'(by omega) = f0.val[g * (2 * lenU.val) + r]'(by
          have hst := (stage_idx_lt_256 s g hg_lt r (by omega)).1; rw [← hlenU] at hst; omega) := by
      intro r hr; simp [lo, block, blockList, List.getElem_take, List.getElem_drop]
    have hhi_get : ∀ (r : Nat) (hr : r < lenU.val),
        hi.val[r]'(by omega) = f0.val[g * (2 * lenU.val) + lenU.val + r]'(by
          have hst := (stage_idx_lt_256 s g hg_lt r (by omega)).2; rw [← hlenU] at hst; omega) := by
      intro r hr; simp only [hi, block, Slice.from_val, blockList, List.getElem_drop, List.getElem_take]; congr 1; omega
    obtain ⟨z2, b1_out, b2_out, b_out, hinner, hb_out, hz2_1, hz2_2,
      ⟨lo_res, hi_res, hlo_res_len, hhi_res_len, hb1_eq, hb2_eq, _, hpost_inner⟩⟩ :=
      inv_inner_loop_spec zk zqk hzk.1 hzk.2.1 hzk.2.2.2
        { iter := cem1, n := cnt1 }
        lenU.val lenU.val
        (fun s' t1 => (match some s' with
          | none => t1
          | some s'' =>
            let cur := t1.iter.slice.val
            let updated := cur.take (g * (2 * lenU.val)) ++ s''.val ++ cur.drop ((g + 1) * (2 * lenU.val))
            if hlen : updated.length ≤ Usize.max then
              { t1 with iter := { t1.iter with slice := Slice.from updated hlen } }
            else t1).iter)
        zInit
        (fun z3 => z3.fst) (fun z3 => z3.snd)
        hlo_len hhi_len rfl (by simp [zInit])
        (fun r hr _ => by
          dsimp only [zInit]
          rw [hlo_get r hr, hhi_get r hr]
          have hst1 := (stage_idx_lt_256 s g hg_lt r (by omega)).1; rw [← hlenU] at hst1
          have hst2 := (stage_idx_lt_256 s g hg_lt r (by omega)).2; rw [← hlenU] at hst2
          exact ⟨(hf0_bd _ hst1).1, (hf0_bd _ hst1).2, (hf0_bd _ hst2).1, (hf0_bd _ hst2).2⟩)
    let block_res : Slice I32 := Slice.from (lo_res.val ++ hi_res.val) (by
      have hlen : (lo_res.val ++ hi_res.val).length = 2 * lenU.val := by
        simp [hlo_res_len, hhi_res_len]; omega
      have hb : blockList.length ≤ f0.val.length := by simp [blockList]
      have hf := f0.property; omega)
    let back_next : core.slice.iter.ChunksExactMut I32 → core.slice.iter.ChunksExactMut I32 :=
      fun cem2 =>
        let cur := cem2.slice.val
        let updated := cur.take (g * (2 * lenU.val)) ++ block_res.val ++ cur.drop ((g + 1) * (2 * lenU.val))
        if hlen : updated.length ≤ Usize.max then
          back { cem2 with slice := Slice.from updated hlen }
        else back cem2
    obtain ⟨k_out, res_next, hres_len, hloop_next, hk_out, hpre_next, hpost_next⟩ :=
      ih back_next k1 cem1 cnt1 hslice hcs hcnt1_val (by omega)
        (by dsimp [cem1]; congr 1; omega) (by rw [hk1_val, hk]; omega)
    let res_val := res_next.val.take (g * (2 * lenU.val)) ++ block_res.val ++ res_next.val.drop ((g + 1) * (2 * lenU.val))
    have hres_val_len : res_val.length = 256 := by
      simp only [res_val, List.length_append, List.length_take, List.length_drop, hres_len, block_res,
        Slice.from_val, hlo_res_len, hhi_res_len]
      have h1 : (g + 1) * (2 * lenU.val) ≤ 256 := by
        have := Nat.mul_le_mul_right (2 * lenU.val) hg_lt; rw [hshape] at this; exact this
      rw [Nat.add_mul, one_mul] at h1; omega
    let res : Slice I32 := Slice.from res_val (by rw [hres_val_len, ← hf0_len]; exact f0.property)
    have hres_len_eq : res.val.length = 256 := by simpa [res] using hres_val_len
    have hres_get_lt : ∀ (j : Nat) (hj : j < 256), j < g * (2 * lenU.val) →
        res.val[j]'(by omega) = f0.val[j]'(by omega) := by
      intro j hj hlt
      have h1 : res.val[j]'(by omega) = res_next.val[j]'(by omega) := by
        simp only [res, Slice.from_val, res_val]
        rw [List.getElem_append_left (by simp [hres_len]; omega)]
        rw [List.getElem_append_left (by simp [hres_len]; omega)]
        simp
      rw [h1]
      exact hpre_next j hj (by
        have : (2 ^ s.val - rem) * (2 * lenU.val) = (g + 1) * (2 * lenU.val) := by congr 1; omega
        rw [this, Nat.add_mul, one_mul]; omega)
    have hres_get_block_lo : ∀ (r : Nat) (hr : r < lenU.val),
        res.val[g * (2 * lenU.val) + r]'(by
          have hst := (stage_idx_lt_256 s g hg_lt r (by omega)).1; rw [← hlenU] at hst; omega) =
        lo_res.val[r]'(by omega) := by
      intro r hr
      simp only [res, Slice.from_val, res_val]
      have htake_len : (res_next.val.take (g * (2 * lenU.val))).length = g * (2 * lenU.val) := by
        simp only [List.length_take, hres_len]
        have h1 : (g + 1) * (2 * lenU.val) ≤ 256 := by
          have := Nat.mul_le_mul_right (2 * lenU.val) hg_lt; rw [hshape] at this; exact this
        rw [Nat.add_mul, one_mul] at h1; omega
      have hblk_len : block_res.val.length = 2 * lenU.val := by
        simp [block_res, hlo_res_len, hhi_res_len]; omega
      rw [List.getElem_append_left (by simp [htake_len, hblk_len]; omega)]
      rw [List.getElem_append_right (by omega)]
      simp only [htake_len, Nat.add_sub_cancel_left, block_res, Slice.from_val]
      rw [List.getElem_append_left (by omega)]
    have hres_get_block_hi : ∀ (r : Nat) (hr : r < lenU.val),
        res.val[g * (2 * lenU.val) + lenU.val + r]'(by
          have hst := (stage_idx_lt_256 s g hg_lt r (by omega)).2; rw [← hlenU] at hst; omega) =
        hi_res.val[r]'(by omega) := by
      intro r hr
      simp only [res, Slice.from_val, res_val]
      have htake_len : (res_next.val.take (g * (2 * lenU.val))).length = g * (2 * lenU.val) := by
        simp only [List.length_take, hres_len]
        have h1 : (g + 1) * (2 * lenU.val) ≤ 256 := by
          have := Nat.mul_le_mul_right (2 * lenU.val) hg_lt; rw [hshape] at this; exact this
        rw [Nat.add_mul, one_mul] at h1; omega
      have hblk_len : block_res.val.length = 2 * lenU.val := by
        simp [block_res, hlo_res_len, hhi_res_len]; omega
      rw [List.getElem_append_left (by simp [htake_len, hblk_len]; omega)]
      rw [List.getElem_append_right (by omega)]
      simp only [htake_len, block_res, Slice.from_val]
      have hsub : g * (2 * lenU.val) + lenU.val + r - g * (2 * lenU.val) = lenU.val + r := by omega
      simp only [hsub]
      rw [List.getElem_append_right (by omega)]
      simp [hlo_res_len]
    have hres_get_gt : ∀ (j : Nat) (hj : j < 256), (g + 1) * (2 * lenU.val) ≤ j →
        res.val[j]'(by omega) = res_next.val[j]'(by omega) := by
      intro j hj hge
      simp only [res, Slice.from_val, res_val]
      have htake_len : (res_next.val.take (g * (2 * lenU.val))).length = g * (2 * lenU.val) := by
        simp only [List.length_take, hres_len]
        have h1 : (g + 1) * (2 * lenU.val) ≤ 256 := by
          have := Nat.mul_le_mul_right (2 * lenU.val) hg_lt; rw [hshape] at this; exact this
        rw [Nat.add_mul, one_mul] at h1; omega
      have hblk_len : block_res.val.length = 2 * lenU.val := by
        simp [block_res, hlo_res_len, hhi_res_len]; omega
      have hleft_len : (res_next.val.take (g * (2 * lenU.val)) ++ block_res.val).length =
          (g + 1) * (2 * lenU.val) := by
        simp [htake_len, hblk_len]; ring
      rw [List.getElem_append_right (by omega)]
      simp only [hleft_len, List.getElem_drop]
      congr 1; omega
    refine ⟨k_out, res, hres_len_eq, ?_, hk_out, hres_get_lt, ?_⟩
    · apply loop_step_cont (a' := (back_next, k1, cem1, cnt1))
      · dsimp only; unfold invLayerBody
        rw [htake_next, bind_tc_ok]; dsimp only
        rw [hzeta_idx, bind_tc_ok, hzqi_idx, bind_tc_ok, hk1, bind_tc_ok, hsplit, bind_tc_ok]; dsimp only
        unfold core.slice.Slice.iter_mut Aeneas.Std.Mono.iter_zip_mut
          core.iter.adapters.zip.Zip.Insts.CoreIterTraitsCollectIntoIterator.into_iter
        simp only [bind_tc_ok]
        rw [hinner, bind_tc_ok]
        dsimp only
        congr 1; congr 1; congr 1; funext cem2
        simp only [hb_out, hb1_eq, hb2_eq]
        dsimp only [zInit, back_next]
        have hcond : lo_res.val.length = (block.val.take lenU.val).length ∧
            hi_res.val.length = (block.val.drop lenU.val).length := by
          simp [block, hblock_len, hlo_res_len, hhi_res_len]; omega
        simp only [hcond, and_self, ↓reduceDIte]
        split <;> rfl
      · rw [hloop_next]
        congr 2
        dsimp only [back_next]
        have hupd_le : (res_next.val.take (g * (2 * lenU.val)) ++ block_res.val ++ res_next.val.drop ((g + 1) * (2 * lenU.val))).length ≤ Usize.max := by change res_val.length ≤ Usize.max; rw [hres_val_len, ← hf0_len]; exact f0.property
        simp only [hupd_le, ↓reduceDIte]
        rfl
    · intro grp hgrp r hr hge
      by_cases hgrpeq : grp = g
      · subst hgrpeq
        dsimp only
        rw [hres_get_block_lo r hr, hres_get_block_hi r hr]
        have hp := hpost_inner r hr (Nat.zero_le r)
        dsimp only [zInit] at hp
        rw [hlo_get r hr, hhi_get r hr] at hp
        refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, ?_, ?_⟩
        · rw [hp.2.2.2.2.1]
          have hil := vcvioInverseStage_left s (fun idx => ((f0.val[idx.val]'(by omega)).val : MLDSA.Coeff))
            g hg_lt r (by omega)
          dsimp only at hil
          have heq_i1 : (⟨g * (2 * lenU.val) + r, by have hst := (stage_idx_lt_256 s g hg_lt r (by omega)).1; rw [← hlenU] at hst; exact hst⟩ : Fin 256) =
              ⟨g * (2 * 2 ^ (7 - s.val)) + r, (stage_idx_lt_256 s g hg_lt r (by omega)).1⟩ := by
            ext; simp [hlenU]
          rw [heq_i1, hil]
          have heq2 : f0.val[g * (2 * lenU.val) + lenU.val + r]'(by
              have hst := (stage_idx_lt_256 s g hg_lt r (by omega)).2; rw [← hlenU] at hst; omega) =
              f0.val[g * (2 * 2 ^ (7 - s.val)) + 2 ^ (7 - s.val) + r]'(by
              rw [hf0_len]; exact (stage_idx_lt_256 s g hg_lt r (by omega)).2) := by
            congr 1; simp [hlenU]
          have heq1 : f0.val[g * (2 * lenU.val) + r]'(by
              have hst := (stage_idx_lt_256 s g hg_lt r (by omega)).1; rw [← hlenU] at hst; omega) =
              f0.val[g * (2 * 2 ^ (7 - s.val)) + r]'(by
              rw [hf0_len]; exact (stage_idx_lt_256 s g hg_lt r (by omega)).1) := by
            congr 1; simp [hlenU]
          rw [heq1, heq2]
        · rw [hp.2.2.2.2.2]
          have hir := vcvioInverseStage_right s (fun idx => ((f0.val[idx.val]'(by omega)).val : MLDSA.Coeff))
            g hg_lt r (by omega)
          dsimp only at hir
          have heq_i2 : (⟨g * (2 * lenU.val) + lenU.val + r, by have hst := (stage_idx_lt_256 s g hg_lt r (by omega)).2; rw [← hlenU] at hst; exact hst⟩ : Fin 256) =
              ⟨g * (2 * 2 ^ (7 - s.val)) + 2 ^ (7 - s.val) + r, (stage_idx_lt_256 s g hg_lt r (by omega)).2⟩ := by
            ext; simp [hlenU]
          rw [heq_i2, hir, hzk.2.2.1, hk]
          have hmul : ((vcvioZeta (2 ^ (s.val + 1) - 1 - g) * R_ZMOD) * R_ZMOD⁻¹) =
              vcvioZeta (2 ^ (s.val + 1) - 1 - g) := by
            have hr_ne : R_ZMOD ≠ 0 := by
              intro h0
              have := r_zmod_eq; rw [h0] at this
              have hval := congrArg ZMod.val this
              change 0 = 4193792 % 8380417 at hval
              omega
            rw [mul_assoc, mul_inv_cancel₀ hr_ne, mul_one]
          have heq2 : f0.val[g * (2 * lenU.val) + lenU.val + r]'(by
              have hst := (stage_idx_lt_256 s g hg_lt r (by omega)).2; rw [← hlenU] at hst; omega) =
              f0.val[g * (2 * 2 ^ (7 - s.val)) + 2 ^ (7 - s.val) + r]'(by
              rw [hf0_len]; exact (stage_idx_lt_256 s g hg_lt r (by omega)).2) := by
            congr 1; simp [hlenU]
          have heq1 : f0.val[g * (2 * lenU.val) + r]'(by
              have hst := (stage_idx_lt_256 s g hg_lt r (by omega)).1; rw [← hlenU] at hst; omega) =
              f0.val[g * (2 * 2 ^ (7 - s.val)) + r]'(by
              rw [hf0_len]; exact (stage_idx_lt_256 s g hg_lt r (by omega)).1) := by
            congr 1; simp [hlenU]
          rw [heq1, heq2, mul_assoc, hmul]; ring
      · have hge_next : 2 ^ s.val - rem ≤ grp := by omega
        have hi1_ge : (g + 1) * (2 * lenU.val) ≤ grp * (2 * lenU.val) + r := by
          have : (g + 1) * (2 * lenU.val) ≤ grp * (2 * lenU.val) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        have hi2_ge : (g + 1) * (2 * lenU.val) ≤ grp * (2 * lenU.val) + lenU.val + r := by omega
        dsimp only
        have hst1 := (stage_idx_lt_256 s grp hgrp r (by omega)).1; rw [← hlenU] at hst1
        have hst2 := (stage_idx_lt_256 s grp hgrp r (by omega)).2; rw [← hlenU] at hst2
        rw [hres_get_gt _ hst1 hi1_ge, hres_get_gt _ hst2 hi2_ge]
        exact hpost_next grp hgrp r hr hge_next

private theorem invLayerFn_spec (s : Fin 8) (lenU countU kU : Usize)
    (hlenU : lenU.val = 2 ^ (7 - s.val))
    (hcountU : countU.val = 2 ^ s.val)
    (hkU : kU.val = 2 ^ (s.val + 1) - 1)
    (zetas : module_lattice.montgomery.Zetas)
    (hzetas : ∀ (idx : Nat) (hidx : idx < 256),
      let zk := zetas.zetas.val[idx]'(by rw [zetas.zetas.property]; exact hidx)
      let zqk := zetas.zetas_qinv.val[idx]'(by rw [zetas.zetas_qinv.property]; exact hidx);
      -4190208 ≤ zk.val ∧ zk.val ≤ 4190208 ∧
      ((zk.val : Int) : MLDSA.Coeff) = vcvioZeta idx * R_ZMOD ∧
      zqk.bv = zk.bv * QINV_I32.bv)
    (f : Std.Array I32 256#usize) (hbd : i32ArrayBounded f Q_INT) :
    ∃ (f' : Std.Array I32 256#usize) (k' : Usize),
      invLayerFn lenU countU f zetas kU = ok (f', k') ∧
      k'.val = 2 ^ s.val - 1 ∧
      i32ArrayBounded f' Q_INT ∧
      ∀ i : Fin 256, i32ArrayToCoeffs f' i = vcvioInverseStage s (i32ArrayToCoeffs f) i := by
  have h2len : ∃ sz : Usize, 2#usize * lenU = ok sz ∧ sz.val = 2 * lenU.val := by
    have hle128 : lenU.val ≤ 2 ^ 7 := by rw [hlenU]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hwp : 2#usize * lenU ⦃ r => r.val = 2 * lenU.val ⦄ := by step; scalar_tac
    exact of_wp hwp
  obtain ⟨sz, hsz, hsz_val⟩ := h2len
  have hsz_pos : sz.val ≠ 0 := by rw [hsz_val, hlenU]; positivity
  have hcem : core.slice.Slice.chunks_exact_mut (Array.to_slice f) sz =
      ok ({ slice := Array.to_slice f, chunk_size := sz.val, i := 0 }, fun cem => cem.slice) := by
    unfold core.slice.Slice.chunks_exact_mut; simp [hsz_pos]
  obtain ⟨k_out, res, hres_len, hloop, hk_out, _, hpost⟩ :=
    invLayerLoop_spec s lenU hlenU zetas hzetas (Array.to_slice f) (by simpa [Array.to_slice] using f.property) (fun j hj => by simpa [Array.to_slice] using hbd j hj)
      (2 ^ s.val) (fun cem1 => cem1) kU { slice := Array.to_slice f, chunk_size := sz.val, i := 0 } countU
      rfl hsz_val hcountU (le_refl _) (by simp) (by simp [hkU])
  let f' : Std.Array I32 256#usize := Array.from res.val hres_len
  refine ⟨f', k_out, ?_, hk_out, ?_, ?_⟩
  · unfold invLayerFn
    rw [montgomery_params_spec, bind_ok]
    simp only [lift, Array.to_slice_mut, bind_ok_prod]
    rw [hsz, bind_ok, hcem, bind_ok_prod]
    unfold Aeneas.Std.Mono.iter_take_mut
      core.iter.adapters.take.Take.Insts.CoreIterTraitsCollectIntoIterator.into_iter
    simp only [bind_ok_prod]
    rw [hloop, bind_ok_prod]
    dsimp only; simp [Array.from_slice, hres_len, f']
  · intro j hj
    have hshape : 2 ^ s.val * (2 * lenU.val) = 256 := by
      rw [hlenU]
      have h1 : s.val < 8 := s.isLt
      have h2 : 2 ^ s.val * (2 * 2 ^ (7 - s.val)) = 2 ^ (s.val + 1 + (7 - s.val)) := by
        rw [← pow_succ', ← pow_add]; ring_nf
      have h3 : s.val + 1 + (7 - s.val) = 8 := by omega
      rw [h2, h3]; norm_num
    have h2l_pos : 0 < 2 * lenU.val := by rw [hlenU]; positivity
    set grp := j / (2 * lenU.val)
    set rem := j % (2 * lenU.val)
    have hgrp : grp < 2 ^ s.val := by rw [Nat.div_lt_iff_lt_mul h2l_pos, hshape]; exact hj
    have hrem : rem < 2 * lenU.val := Nat.mod_lt j h2l_pos
    have hj_eq : j = grp * (2 * lenU.val) + rem := by have hd := Nat.div_add_mod j (2 * lenU.val); change (2 * lenU.val) * grp + rem = j at hd; rw [Nat.mul_comm] at hd; omega
    by_cases hlt : rem < lenU.val
    · have hp := hpost grp hgrp rem hlt (by rw [Nat.sub_self]; exact Nat.zero_le _)
      have hidx : grp * (2 * lenU.val) + rem = j := hj_eq.symm
      have hget : f'.val[j]'(by rw [f'.property]; exact hj) = res.val[grp * (2 * lenU.val) + rem]'(by omega) := by simp [f', hidx]
      rw [hget]; exact ⟨hp.1, hp.2.1⟩
    · have hr : rem - lenU.val < lenU.val := by omega
      have hp := hpost grp hgrp (rem - lenU.val) hr (by rw [Nat.sub_self]; exact Nat.zero_le _)
      have hidx : grp * (2 * lenU.val) + lenU.val + (rem - lenU.val) = j := by omega
      have hget : f'.val[j]'(by rw [f'.property]; exact hj) = res.val[grp * (2 * lenU.val) + lenU.val + (rem - lenU.val)]'(by omega) := by simp [f', hidx]
      rw [hget]; exact ⟨hp.2.2.1, hp.2.2.2.1⟩
  · intro i
    have hshape : 2 ^ s.val * (2 * lenU.val) = 256 := by
      rw [hlenU]
      have h1 : s.val < 8 := s.isLt
      have h2 : 2 ^ s.val * (2 * 2 ^ (7 - s.val)) = 2 ^ (s.val + 1 + (7 - s.val)) := by
        rw [← pow_succ', ← pow_add]; ring_nf
      have h3 : s.val + 1 + (7 - s.val) = 8 := by omega
      rw [h2, h3]; norm_num
    have h2l_pos : 0 < 2 * lenU.val := by rw [hlenU]; positivity
    set grp := i.val / (2 * lenU.val)
    set rem := i.val % (2 * lenU.val)
    have hgrp : grp < 2 ^ s.val := by rw [Nat.div_lt_iff_lt_mul h2l_pos, hshape]; exact i.isLt
    have hrem : rem < 2 * lenU.val := Nat.mod_lt i.val h2l_pos
    have hi_eq : i.val = grp * (2 * lenU.val) + rem := by have hd := Nat.div_add_mod i.val (2 * lenU.val); change (2 * lenU.val) * grp + rem = i.val at hd; rw [Nat.mul_comm] at hd; omega
    by_cases hlt : rem < lenU.val
    · have hp := hpost grp hgrp rem hlt (by rw [Nat.sub_self]; exact Nat.zero_le _)
      have hfin : (⟨grp * (2 * lenU.val) + rem, by omega⟩ : Fin 256) = i := by ext; exact hi_eq.symm
      have heq := hp.2.2.2.2.1
      rw [hfin] at heq
      unfold i32ArrayToCoeffs; simpa [f', hi_eq] using heq
    · have hr : rem - lenU.val < lenU.val := by omega
      have hp := hpost grp hgrp (rem - lenU.val) hr (by rw [Nat.sub_self]; exact Nat.zero_le _)
      have hfin : (⟨grp * (2 * lenU.val) + lenU.val + (rem - lenU.val), by omega⟩ : Fin 256) = i := by ext; dsimp only; omega
      have heq := hp.2.2.2.2.2
      rw [hfin] at heq
      have hidx : grp * (2 * lenU.val) + lenU.val + (rem - lenU.val) = i.val := by omega
      unfold i32ArrayToCoeffs; simpa [f', hidx] using heq

private theorem ntt_inverse_scale_loop_spec (scale scale_qinv : I32)
    (hs_qinv : scale_qinv.bv = scale.bv * QINV_I32.bv)
    (hs_bd : -4190208 ≤ scale.val ∧ scale.val ≤ 4190208) :
    ∀ (rem : Nat)
      (iter : core.slice.iter.IterMut I32)
      (back : core.slice.iter.IterMut I32 → core.slice.iter.IterMut I32),
      (hlen : iter.slice.val.length = 256) →
      iter.i + rem = 256 →
      ∃ (res : Slice I32) (hres_len : res.val.length = 256),
        module_lattice.montgomery.ntt_inverse_loop iter back scale scale_qinv 8380417#i32 =
          ok (back { iter with i := 256, slice := res }) ∧
        (∀ (j : Nat) (hj : j < 256), j < iter.i →
          res.val[j]'(by omega) = iter.slice.val[j]'(by omega)) ∧
        (∀ (j : Nat) (hj : j < 256), iter.i ≤ j →
          let x := iter.slice.val[j]'(by omega)
          let y := res.val[j]'(by omega);
          -Q_INT ≤ y.val ∧ y.val < Q_INT ∧
          ((y.val : Int) : MLDSA.Coeff) =
            ((x.val : Int) : MLDSA.Coeff) * ((scale.val : Int) : MLDSA.Coeff) * R_ZMOD⁻¹) := by
  intro rem
  induction rem with
  | zero =>
    intro iter back hlen hsum
    have hge : ¬(iter.i < iter.slice.val.length) := by omega
    have hi256 : iter.i = 256 := by omega
    refine ⟨iter.slice, hlen, ?_, fun _ _ _ => rfl, fun j hj hle => by omega⟩
    unfold module_lattice.montgomery.ntt_inverse_loop
    apply loop_step_done
    dsimp only; unfold module_lattice.montgomery.ntt_inverse_loop.body
    unfold core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIterator.next
    simp only [iter_mut_next_none iter hge, bind_ok]
    congr 3; cases iter; simp at hi256; subst hi256; rfl
  | succ rem ih =>
    intro iter back hlen hsum
    set idx := iter.i
    have hlt : iter.i < iter.slice.val.length := by omega
    set x := iter.slice.val[idx]'(by omega)
    obtain ⟨x1, hx1, hx1_lo, hx1_hi, hx1_eq⟩ := fqmul_lane_inv_spec x scale scale_qinv hs_qinv hs_bd
    let iter1 : core.slice.iter.IterMut I32 := { iter with i := idx + 1 }
    let back1 : core.slice.iter.IterMut I32 → core.slice.iter.IterMut I32 :=
      fun (im : core.slice.iter.IterMut I32) => back { im with slice := im.slice.setAtNat idx x1 }
    obtain ⟨res1, hres1_len, hloop1, hpre1, hpost1⟩ :=
      ih iter1 back1 hlen (by dsimp [iter1]; omega)
    let res : Slice I32 := res1.setAtNat idx x1
    refine ⟨res, by simp [res, Slice.setAtNat, hres1_len], ?_, ?_, ?_⟩
    · unfold module_lattice.montgomery.ntt_inverse_loop
      apply loop_step_cont (a' := (iter1, back1))
      · dsimp only; unfold module_lattice.montgomery.ntt_inverse_loop.body
        unfold core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIterator.next
        rw [iter_mut_next_some iter hlt, bind_ok]; dsimp only
        calc _ = (do let x1 ← _; ok (cont (iter1, fun (im : core.slice.iter.IterMut I32) => back { im with slice := im.slice.setAtNat idx x1 }))) := rfl
          _ = _ := by rw [hx1, bind_tc_ok]
      · exact hloop1
    · intro j hj hltj
      have hne : j ≠ idx := by omega
      have h1 : res.val[j]'(by simp [res, Slice.setAtNat, hres1_len, hj]) = res1.val[j]'(by omega) := by
        simp [res, Slice.setAtNat, List.getElem_set_ne (Ne.symm hne)]
      rw [h1]; exact hpre1 j hj (by dsimp [iter1]; omega)
    · intro j hj hge
      by_cases hjeq : j = idx
      · subst hjeq
        have h1 : res.val[idx]'(by simp [res, Slice.setAtNat, hres1_len, hj]) = x1 := by
          simp [res, Slice.setAtNat, hres1_len, hj]
        dsimp only; rw [h1]
        exact ⟨by unfold Q_INT; omega, by unfold Q_INT; omega, hx1_eq⟩
      · have hne : j ≠ idx := hjeq
        have h1 : res.val[j]'(by simp [res, Slice.setAtNat, hres1_len, hj]) = res1.val[j]'(by omega) := by
          simp [res, Slice.setAtNat, List.getElem_set_ne (Ne.symm hne)]
        dsimp only; rw [h1]; exact hpost1 j hj (by dsimp [iter1]; omega)

/-- **Portable Inverse NTT Refinement**:
`module_lattice.montgomery.ntt_inverse input z` succeeds on any canonical 256-element
NTT polynomial `input` (with `ml_dsa.ntt.ZETAS`), returns canonical coefficients `< q`,
and refines `MLDSA.Concrete.invNTT`. -/
theorem montgomery_ntt_inverse_spec (input : Std.Array module_lattice.algebra.Elem 256#usize)
    (hcan : elemArrayCanonical input) :
    ∃ out : Std.Array module_lattice.algebra.Elem 256#usize,
      (do let z ← ml_dsa.ntt.ZETAS; module_lattice.montgomery.ntt_inverse input z) = ok out ∧
      elemArrayCanonical out ∧
      ∀ i : Fin 256, elemArrayToCoeffs out i =
        (MLDSA.Concrete.invNTT ⟨Vector.ofFn (elemArrayToCoeffs input)⟩).get i := by
  obtain ⟨z, hz, hzq, hz_scale, hz_sq, hz_spec⟩ := ml_dsa_ntt_zetas_spec
  rw [hz, bind_ok]
  unfold module_lattice.montgomery.ntt_inverse
  rw [montgomery_params_spec, bind_ok]
  have hpeq : Aeneas.Std.Mono.partial_eq_eq z.q 8380417#i32 = ok true := by
    rw [hzq]; rfl
  rw [hpeq, bind_ok]; dsimp only
  obtain ⟨f0, hf0, hbd0, hc0⟩ := array_from_fn_elem_spec input hcan
  rw [hf0, bind_ok]
  have hk0 : (256#usize : Usize) - 1#usize = ok 255#usize :=
    eq_ok_of_wp (by step; apply UScalar.eq_of_val_eq; scalar_tac)
  rw [hk0, bind_ok]; simp only [↓reduceIte]
  have h0_eq : module_lattice.montgomery.ntt_inverse_layer = invLayerFn 1#usize 128#usize := rfl
  have h1_eq : module_lattice.montgomery.ntt_inverse_layer_1 = invLayerFn 2#usize 64#usize := rfl
  have h2_eq : module_lattice.montgomery.ntt_inverse_layer_2 = invLayerFn 4#usize 32#usize := rfl
  have h3_eq : module_lattice.montgomery.ntt_inverse_layer_3 = invLayerFn 8#usize 16#usize := rfl
  have h4_eq : module_lattice.montgomery.ntt_inverse_layer_4 = invLayerFn 16#usize 8#usize := rfl
  have h5_eq : module_lattice.montgomery.ntt_inverse_layer_5 = invLayerFn 32#usize 4#usize := rfl
  have h6_eq : module_lattice.montgomery.ntt_inverse_layer_6 = invLayerFn 64#usize 2#usize := rfl
  have h7_eq : module_lattice.montgomery.ntt_inverse_layer_7 = invLayerFn 128#usize 1#usize := rfl
  obtain ⟨f1, k1, hL0, hk1, hbd1, hc1⟩ := invLayerFn_spec 7 1#usize 128#usize 255#usize rfl rfl rfl z hz_spec f0 hbd0
  obtain ⟨f2, k2, hL1, hk2, hbd2, hc2⟩ := invLayerFn_spec 6 2#usize 64#usize k1 rfl rfl hk1 z hz_spec f1 hbd1
  obtain ⟨f3, k3, hL2, hk3, hbd3, hc3⟩ := invLayerFn_spec 5 4#usize 32#usize k2 rfl rfl hk2 z hz_spec f2 hbd2
  obtain ⟨f4, k4, hL3, hk4, hbd4, hc4⟩ := invLayerFn_spec 4 8#usize 16#usize k3 rfl rfl hk3 z hz_spec f3 hbd3
  obtain ⟨f5, k5, hL4, hk5, hbd5, hc5⟩ := invLayerFn_spec 3 16#usize 8#usize k4 rfl rfl hk4 z hz_spec f4 hbd4
  obtain ⟨f6, k6, hL5, hk6, hbd6, hc6⟩ := invLayerFn_spec 2 32#usize 4#usize k5 rfl rfl hk5 z hz_spec f5 hbd5
  obtain ⟨f7, k7, hL6, hk7, hbd7, hc7⟩ := invLayerFn_spec 1 64#usize 2#usize k6 rfl rfl hk6 z hz_spec f6 hbd6
  obtain ⟨f8, k8, hL7, hk8, hbd8, hc8⟩ := invLayerFn_spec 0 128#usize 1#usize k7 rfl rfl hk7 z hz_spec f7 hbd7
  rw [h0_eq, hL0, bind_ok_prod, h1_eq, hL1, bind_ok_prod, h2_eq, hL2, bind_ok_prod,
    h3_eq, hL3, bind_ok_prod, h4_eq, hL4, bind_ok_prod, h5_eq, hL5, bind_ok_prod,
    h6_eq, hL6, bind_ok_prod, h7_eq, hL7, bind_ok_prod]
  have hk8_eq : k8 = 0#usize := UScalar.eq_of_val_eq hk8
  simp only [hk8_eq, decide_true, massert, ↓reduceIte, bind_ok]
  unfold MutArrayI32256.Insts.CoreIterTraitsCollectIntoIterator.into_iter
  rw [bind_ok_prod]
  obtain ⟨res, hres_len, hsc, _, hres_post⟩ := ntt_inverse_scale_loop_spec z.inv_scale z.inv_scale_qinv hz_sq (by rw [hz_scale]; decide)
    256 { slice := Array.to_slice f8, i := 0 } (fun im => im) (by simpa [Array.to_slice] using f8.property) (by simp)
  rw [hsc, bind_ok]; dsimp only
  simp only [hres_len, ↓reduceDIte]
  let f9 : Std.Array I32 256#usize := Array.from res.val hres_len
  obtain ⟨out, hout, hout_spec⟩ := canonicalize_spec f9 (fun j hj => by
    have hp := hres_post j hj (Nat.zero_le _)
    unfold Q_INT at hp; simpa [f9] using ⟨hp.1, hp.2.1⟩)
  refine ⟨out, hout, fun j hj => (hout_spec j hj).1, fun i => ?_⟩
  have h1 := (hout_spec i.val i.isLt).2
  have h2 := (hres_post i.val i.isLt (Nat.zero_le _)).2.2
  change ((out.val[i.val]'(by rw [out.property]; exact i.isLt)).val : MLDSA.Coeff) = _
  rw [h1]
  have hf9_i : (f9.val[i.val]'(by rw [f9.property]; exact i.isLt)) = res.val[i.val]'(by omega) := by simp [f9]
  rw [hf9_i, h2, hz_scale]
  have hscale_eq : (((16382#i32).val : Int) : MLDSA.Coeff) * R_ZMOD⁻¹ = MLDSA.Concrete.nInv := by
    have hnr := nInv_mul_r_eq
    have hr_ne : R_ZMOD ≠ 0 := by
      intro h0
      have := r_zmod_eq; rw [h0] at this
      have hval := congrArg ZMod.val this
      change 0 = 4193792 % 8380417 at hval
      omega
    have h16382 : (((16382#i32).val : Int) : MLDSA.Coeff) = MLDSA.Concrete.nInv * R_ZMOD := hnr.symm
    rw [h16382, mul_assoc, mul_inv_cancel₀ r_zmod_ne_zero, mul_one]
  rw [mul_assoc, hscale_eq, mul_comm]
  dsimp only; simp only [Array.to_slice, Slice.from_val]; change MLDSA.Concrete.nInv * i32ArrayToCoeffs f8 i = _
  erw [vcvioInvNtt_eq_stages]
  congr 1
  have hstep : ∀ (a b : Fin 256 → MLDSA.Coeff) (s : Fin 8),
      (∀ j, a j = b j) → ∀ j, vcvioInverseStage s a j = vcvioInverseStage s b j := by
    intro a b s h j; congr 1; funext x; exact h x
  have hc0' : ∀ j : Fin 256, i32ArrayToCoeffs f0 j = (Vector.ofFn (elemArrayToCoeffs input)).get j := by
    intro j; simp [hc0]
  rw [hc8, hstep _ _ 0 hc7, hstep _ _ 0 (hstep _ _ 1 hc6),
    hstep _ _ 0 (hstep _ _ 1 (hstep _ _ 2 hc5)),
    hstep _ _ 0 (hstep _ _ 1 (hstep _ _ 2 (hstep _ _ 3 hc4))),
    hstep _ _ 0 (hstep _ _ 1 (hstep _ _ 2 (hstep _ _ 3 (hstep _ _ 4 hc3)))),
    hstep _ _ 0 (hstep _ _ 1 (hstep _ _ 2 (hstep _ _ 3 (hstep _ _ 4 (hstep _ _ 5 hc2))))),
    hstep _ _ 0 (hstep _ _ 1 (hstep _ _ 2 (hstep _ _ 3 (hstep _ _ 4 (hstep _ _ 5 (hstep _ _ 6 hc1)))))),
    hstep _ _ 0 (hstep _ _ 1 (hstep _ _ 2 (hstep _ _ 3 (hstep _ _ 4 (hstep _ _ 5 (hstep _ _ 6 (hstep _ _ 7 hc0')))))))]
  rfl

-- ============================================================================
-- `ml_dsa.ntt.dot_minus_portable` Refinement
-- ============================================================================

private theorem signed_elem_spec (e : module_lattice.algebra.Elem) (hlt : e.val < 8380417) :
    ∃ x : I32, module_lattice.montgomery.signed e = ok x ∧
      x.val = (e.val : Int) ∧ ((x.val : Int) : MLDSA.Coeff) = ((e.val : Nat) : MLDSA.Coeff) := by
  unfold module_lattice.montgomery.signed
  have hbv := elem_to_i32_val e hlt
  refine ⟨⟨e.bv⟩, rfl, hbv, ?_⟩
  rw [hbv]; norm_cast

private theorem dot_minus_portable_inner_add_spec
    (ak bk : module_lattice.algebra.NttPolynomial)
    (hak : elemArrayCanonical ak) (hbk : elemArrayCanonical bk)
    (M : Int) (hM : 0 ≤ M) (hM_max : (M + 1) * Q_INT ≤ 2147483647) :
    ∀ (rem : Nat) (s : Usize) (acc : Std.Array I32 256#usize),
      s.val + rem = 256 →
      (∀ (j : Nat) (hj : j < 256), s.val ≤ j →
        -(M * Q_INT) ≤ (acc.val[j]'(by rw [acc.property]; exact hj)).val ∧
        (acc.val[j]'(by rw [acc.property]; exact hj)).val ≤ M * Q_INT) →
      ∃ acc' : Std.Array I32 256#usize,
        ml_dsa.ntt.dot_minus_portable_loop0_loop0 { start := s, «end» := 256#usize } acc ak bk = ok acc' ∧
        (∀ (j : Nat) (hj : j < 256), j < s.val →
          acc'.val[j]'(by rw [acc'.property]; exact hj) = acc.val[j]'(by rw [acc.property]; exact hj)) ∧
        (∀ (j : Nat) (hj : j < 256), s.val ≤ j →
          let prev := acc.val[j]'(by rw [acc.property]; exact hj)
          let cur := acc'.val[j]'(by rw [acc'.property]; exact hj);
          -((M + 1) * Q_INT) ≤ cur.val ∧ cur.val ≤ (M + 1) * Q_INT ∧
          ((cur.val : Int) : MLDSA.Coeff) = ((prev.val : Int) : MLDSA.Coeff) +
            elemArrayToCoeffs ak ⟨j, hj⟩ * elemArrayToCoeffs bk ⟨j, hj⟩ * R_ZMOD⁻¹) := by
  intro rem
  induction rem with
  | zero =>
    intro s acc hsum _
    have hge : ¬(s < 256#usize) := by
      scalar_tac
    refine ⟨acc, ?_, fun _ _ _ => rfl, fun j hj hle => by omega⟩
    unfold ml_dsa.ntt.dot_minus_portable_loop0_loop0
    apply loop_step_done
    dsimp only; unfold ml_dsa.ntt.dot_minus_portable_loop0_loop0.body
    unfold Aeneas.Std.Mono.range_next_usize
    simp [hge, bind_ok]
  | succ rem ih =>
    intro s acc hsum hbd
    have hlt : s < 256#usize := (by scalar_tac)
    have hs_lt : s.val < 256 := by omega
    have hs1_ok : ∃ s1 : Usize, s + 1#usize = ok s1 ∧ s1.val = s.val + 1 := by
      have hwp : s + 1#usize ⦃ r => r.val = s.val + 1 ⦄ := by step; scalar_tac
      exact of_wp hwp
    obtain ⟨s1, hs1, hs1_val⟩ := hs1_ok
    have ha_idx : Aeneas.Std.Mono.ha_index_usize ak s = ok (ak.val[s.val]'(by rw [ak.property]; exact hs_lt)) := array_idx_ok ak s hs_lt
    have hb_idx : Aeneas.Std.Mono.ha_index_usize bk s = ok (bk.val[s.val]'(by rw [bk.property]; exact hs_lt)) := array_idx_ok bk s hs_lt
    obtain ⟨xi, hxi, hxi_val, hxi_eq⟩ := signed_elem_spec _ (hak s.val hs_lt)
    obtain ⟨yi, hyi, hyi_val, hyi_eq⟩ := signed_elem_spec _ (hbk s.val hs_lt)
    obtain ⟨wide, hwm, hwide_val⟩ := mul_i32_spec xi yi
    have hwide_bd : -(2 ^ 31 : Int) * Q_INT ≤ wide.val ∧ wide.val < (2 ^ 31 : Int) * Q_INT := by
      rw [hwide_val, hxi_val, hyi_val]
      have h1 := hak s.val hs_lt; have h2 := hbk s.val hs_lt
      unfold Q_INT; constructor <;> nlinarith
    obtain ⟨mr, hmr, hmr_lo, hmr_hi, hmr_eq⟩ := montgomery_reduce_inv_spec wide (by unfold Q_INT at hwide_bd; omega)
    have hacc_idx := array_idx_ok acc s hs_lt
    set prev := acc.val[s.val]'(by rw [acc.property]; exact hs_lt)
    have hprev_bd := hbd s.val hs_lt (le_refl _)
    have hadd_ok : ∃ nxt : I32, prev + mr = ok nxt ∧ nxt.val = prev.val + mr.val := by
      have hwp : prev + mr ⦃ r => r.val = prev.val + mr.val ⦄ := by
        step; nlinarith
      exact of_wp hwp
    obtain ⟨nxt, hnxt, hnxt_val⟩ := hadd_ok
    obtain ⟨_, back_acc, hmut, hback_acc⟩ := array_idx_mut_ok acc s hs_lt
    let acc1 := back_acc nxt
    obtain ⟨acc', hloop, hpre, hpost⟩ := ih s1 acc1 (by omega) (fun j hj hge => by
      have hne : j ≠ s.val := by omega
      have hget : acc1.val[j]'(by rw [acc1.property]; exact hj) = acc.val[j]'(by rw [acc.property]; exact hj) := by
        simp [acc1, hback_acc, List.getElem_set_ne (Ne.symm hne)]
      rw [hget]; exact hbd j hj (by omega))
    refine ⟨acc', ?_, ?_, ?_⟩
    · unfold ml_dsa.ntt.dot_minus_portable_loop0_loop0
      apply loop_step_cont (a' := ({ start := s1, «end» := 256#usize }, acc1, ak, bk))
      · dsimp only; unfold ml_dsa.ntt.dot_minus_portable_loop0_loop0.body
        unfold Aeneas.Std.Mono.range_next_usize
        rw [if_pos hlt, hs1, bind_ok, bind_ok_prod]; dsimp only
        unfold I32.Insts.Module_latticeMontgomeryLane.widening_mul
        rw [ha_idx, bind_ok, hxi, bind_ok, hb_idx, bind_ok, hyi, bind_ok, hwm, bind_ok,
          hmr, bind_ok, hacc_idx, bind_ok, hnxt, bind_ok, hmut, bind_ok_prod]
      · exact hloop
    · intro j hj hltj
      have h1 := hpre j hj (by omega)
      have hne : j ≠ s.val := by omega
      have h2 : acc1.val[j]'(by rw [acc1.property]; exact hj) = acc.val[j]'(by rw [acc.property]; exact hj) := by
        simp [acc1, hback_acc, List.getElem_set_ne (Ne.symm hne)]
      rw [h1, h2]
    · intro j hj hge
      by_cases hjeq : j = s.val
      · subst hjeq
        have h1 := hpre s.val hj (by omega)
        have h2 : acc1.val[s.val]'(by rw [acc1.property]; exact hj) = nxt := by
          simp [acc1, hback_acc, acc.property, hj]
        dsimp only; rw [h1, h2]
        refine ⟨by nlinarith, by nlinarith, ?_⟩
        rw [hnxt_val]; push_cast; rw [hmr_eq, hwide_val]; push_cast
        rw [hxi_eq, hyi_eq]; rfl
      · have hne : j ≠ s.val := hjeq
        have hp := hpost j hj (by omega)
        have h2 : acc1.val[j]'(by rw [acc1.property]; exact hj) = acc.val[j]'(by rw [acc.property]; exact hj) := by
          simp [acc1, hback_acc, List.getElem_set_ne (Ne.symm hne)]
        dsimp only at hp ⊢; rw [h2] at hp; exact hp

private theorem dot_minus_portable_outer_spec
    (a b : Slice module_lattice.algebra.NttPolynomial)
    (hlen : a.val.length = b.val.length)
    (hlt256 : a.val.length < 256)
    (ha_can : ∀ (k : Nat) (hk : k < a.val.length), elemArrayCanonical (a.val[k]'hk))
    (hb_can : ∀ (k : Nat) (hk : k < b.val.length), elemArrayCanonical (b.val[k]'hk)) :
    ∀ (rem : Nat) (kU : Usize) (acc : Std.Array I32 256#usize),
      kU.val + rem = a.val.length →
      (∀ (j : Nat) (hj : j < 256),
        -((kU.val : Int) * Q_INT) ≤ (acc.val[j]'(by rw [acc.property]; exact hj)).val ∧
        (acc.val[j]'(by rw [acc.property]; exact hj)).val ≤ (kU.val : Int) * Q_INT ∧
        (((acc.val[j]'(by rw [acc.property]; exact hj)).val : Int) : MLDSA.Coeff) =
          (∑ idx ∈ Finset.range kU.val,
            if h : idx < a.val.length then
              elemArrayToCoeffs (a.val[idx]'h) ⟨j, hj⟩ * elemArrayToCoeffs (b.val[idx]'(by omega)) ⟨j, hj⟩
            else 0) * R_ZMOD⁻¹) →
      ∃ acc' : Std.Array I32 256#usize,
        ml_dsa.ntt.dot_minus_portable_loop0 { start := kU, «end» := Slice.len a } a b acc = ok acc' ∧
        (∀ (j : Nat) (hj : j < 256),
          -((a.val.length : Int) * Q_INT) ≤ (acc'.val[j]'(by rw [acc'.property]; exact hj)).val ∧
          (acc'.val[j]'(by rw [acc'.property]; exact hj)).val ≤ (a.val.length : Int) * Q_INT ∧
          (((acc'.val[j]'(by rw [acc'.property]; exact hj)).val : Int) : MLDSA.Coeff) =
            (∑ idx ∈ Finset.range a.val.length,
              if h : idx < a.val.length then
                elemArrayToCoeffs (a.val[idx]'h) ⟨j, hj⟩ * elemArrayToCoeffs (b.val[idx]'(by omega)) ⟨j, hj⟩
              else 0) * R_ZMOD⁻¹) := by
  intro rem
  induction rem with
  | zero =>
    intro kU acc hsum hinv
    have hkeq : kU.val = a.val.length := by omega
    have hge : ¬(kU < Slice.len a) := by
      scalar_tac
    refine ⟨acc, ?_, by simpa [hkeq] using hinv⟩
    unfold ml_dsa.ntt.dot_minus_portable_loop0
    apply loop_step_done
    dsimp only; unfold ml_dsa.ntt.dot_minus_portable_loop0.body
    unfold Aeneas.Std.Mono.range_next_usize
    simp [hge, bind_ok]
  | succ rem ih =>
    intro kU acc hsum hinv
    have hlt : kU < Slice.len a := (by scalar_tac)
    have hk_lt : kU.val < a.val.length := by omega
    have hk1_ok : ∃ k1 : Usize, kU + 1#usize = ok k1 ∧ k1.val = kU.val + 1 := by
      have hwp : kU + 1#usize ⦃ r => r.val = kU.val + 1 ⦄ := by step; scalar_tac
      exact of_wp hwp
    obtain ⟨k1, hk1, hk1_val⟩ := hk1_ok
    have ha_idx := slice_idx_ok a kU hk_lt
    have hb_idx := slice_idx_ok b kU (by omega)
    obtain ⟨acc1, hinner, _, hpost⟩ := dot_minus_portable_inner_add_spec
      (a.val[kU.val]'hk_lt) (b.val[kU.val]'(by omega)) (ha_can kU.val hk_lt) (hb_can kU.val (by omega))
      (kU.val : Int) (by omega) (by unfold Q_INT; omega) 256 0#usize acc (by decide)
      (fun j hj _ => ⟨(hinv j hj).1, (hinv j hj).2.1⟩)
    obtain ⟨acc', hloop, hinv'⟩ := ih k1 acc1 (by omega) (fun j hj => by
      have hp := hpost j hj (Nat.zero_le _)
      have hi := (hinv j hj).2.2
      refine ⟨by push_cast [hk1_val]; exact hp.1, by push_cast [hk1_val]; exact hp.2.1, ?_⟩
      rw [hp.2.2, hi, hk1_val, Finset.sum_range_succ, dif_pos hk_lt]
      ring)
    refine ⟨acc', ?_, hinv'⟩
    unfold ml_dsa.ntt.dot_minus_portable_loop0
    apply loop_step_cont (a' := ({ start := k1, «end» := Slice.len a }, acc1))
    · dsimp only; unfold ml_dsa.ntt.dot_minus_portable_loop0.body
      unfold Aeneas.Std.Mono.range_next_usize Aeneas.Std.Mono.range_into_iter
      rw [if_pos hlt, hk1, bind_ok, bind_ok_prod]; dsimp only
      rw [ha_idx, bind_ok, hb_idx, bind_ok, bind_ok, hinner, bind_ok]
    · exact hloop

private theorem dot_minus_portable_sub_spec
    (c d : module_lattice.algebra.NttPolynomial)
    (hc : elemArrayCanonical c) (hd : elemArrayCanonical d)
    (M : Int) (hM : 0 ≤ M) (hM_max : (M + 1) * Q_INT ≤ 2147483647) :
    ∀ (rem : Nat) (s : Usize) (acc : Std.Array I32 256#usize),
      s.val + rem = 256 →
      (∀ (j : Nat) (hj : j < 256), s.val ≤ j →
        -(M * Q_INT) ≤ (acc.val[j]'(by rw [acc.property]; exact hj)).val ∧
        (acc.val[j]'(by rw [acc.property]; exact hj)).val ≤ M * Q_INT) →
      ∃ acc' : Std.Array I32 256#usize,
        ml_dsa.ntt.dot_minus_portable_loop3 { start := s, «end» := 256#usize } c d acc = ok acc' ∧
        (∀ (j : Nat) (hj : j < 256), j < s.val →
          acc'.val[j]'(by rw [acc'.property]; exact hj) = acc.val[j]'(by rw [acc.property]; exact hj)) ∧
        (∀ (j : Nat) (hj : j < 256), s.val ≤ j →
          let prev := acc.val[j]'(by rw [acc.property]; exact hj)
          let cur := acc'.val[j]'(by rw [acc'.property]; exact hj);
          -((M + 1) * Q_INT) ≤ cur.val ∧ cur.val ≤ (M + 1) * Q_INT ∧
          ((cur.val : Int) : MLDSA.Coeff) = ((prev.val : Int) : MLDSA.Coeff) -
            elemArrayToCoeffs c ⟨j, hj⟩ * elemArrayToCoeffs d ⟨j, hj⟩ * R_ZMOD⁻¹) := by
  intro rem
  induction rem with
  | zero =>
    intro s acc hsum _
    have hge : ¬(s < 256#usize) := by
      scalar_tac
    refine ⟨acc, ?_, fun _ _ _ => rfl, fun j hj hle => by omega⟩
    unfold ml_dsa.ntt.dot_minus_portable_loop3
    apply loop_step_done
    dsimp only; unfold ml_dsa.ntt.dot_minus_portable_loop3.body
    unfold Aeneas.Std.Mono.range_next_usize
    simp [hge, bind_ok]
  | succ rem ih =>
    intro s acc hsum hbd
    have hlt : s < 256#usize := (by scalar_tac)
    have hs_lt : s.val < 256 := by omega
    have hs1_ok : ∃ s1 : Usize, s + 1#usize = ok s1 ∧ s1.val = s.val + 1 := by
      have hwp : s + 1#usize ⦃ r => r.val = s.val + 1 ⦄ := by step; scalar_tac
      exact of_wp hwp
    obtain ⟨s1, hs1, hs1_val⟩ := hs1_ok
    have hc_idx : Aeneas.Std.Mono.ha_index_usize c s = ok (c.val[s.val]'(by rw [c.property]; exact hs_lt)) := array_idx_ok c s hs_lt
    have hd_idx : Aeneas.Std.Mono.ha_index_usize d s = ok (d.val[s.val]'(by rw [d.property]; exact hs_lt)) := array_idx_ok d s hs_lt
    obtain ⟨xi, hxi, hxi_val, hxi_eq⟩ := signed_elem_spec _ (hc s.val hs_lt)
    obtain ⟨yi, hyi, hyi_val, hyi_eq⟩ := signed_elem_spec _ (hd s.val hs_lt)
    obtain ⟨wide, hwm, hwide_val⟩ := mul_i32_spec xi yi
    have hwide_bd : -(2 ^ 31 : Int) * Q_INT ≤ wide.val ∧ wide.val < (2 ^ 31 : Int) * Q_INT := by
      rw [hwide_val, hxi_val, hyi_val]
      have h1 := hc s.val hs_lt; have h2 := hd s.val hs_lt
      unfold Q_INT; constructor <;> nlinarith
    obtain ⟨mr, hmr, hmr_lo, hmr_hi, hmr_eq⟩ := montgomery_reduce_inv_spec wide (by unfold Q_INT at hwide_bd; omega)
    have hacc_idx := array_idx_ok acc s hs_lt
    set prev := acc.val[s.val]'(by rw [acc.property]; exact hs_lt)
    have hprev_bd := hbd s.val hs_lt (le_refl _)
    have hsub_ok : ∃ nxt : I32, prev - mr = ok nxt ∧ nxt.val = prev.val - mr.val := by
      have hwp : prev - mr ⦃ r => r.val = prev.val - mr.val ⦄ := by step; nlinarith
      exact of_wp hwp
    obtain ⟨nxt, hnxt, hnxt_val⟩ := hsub_ok
    obtain ⟨_, back_acc, hmut, hback_acc⟩ := array_idx_mut_ok acc s hs_lt
    let acc1 := back_acc nxt
    obtain ⟨acc', hloop, hpre, hpost⟩ := ih s1 acc1 (by omega) (fun j hj hge => by
      have hne : j ≠ s.val := by omega
      have hget : acc1.val[j]'(by rw [acc1.property]; exact hj) = acc.val[j]'(by rw [acc.property]; exact hj) := by
        simp [acc1, hback_acc, List.getElem_set_ne (Ne.symm hne)]
      rw [hget]; exact hbd j hj (by omega))
    refine ⟨acc', ?_, ?_, ?_⟩
    · unfold ml_dsa.ntt.dot_minus_portable_loop3
      apply loop_step_cont (a' := ({ start := s1, «end» := 256#usize }, c, d, acc1))
      · dsimp only; unfold ml_dsa.ntt.dot_minus_portable_loop3.body
        unfold Aeneas.Std.Mono.range_next_usize
        rw [if_pos hlt, hs1, bind_ok, bind_ok_prod]; dsimp only
        unfold I32.Insts.Module_latticeMontgomeryLane.widening_mul
        rw [hc_idx, bind_ok, hxi, bind_ok, hd_idx, bind_ok, hyi, bind_ok, hwm, bind_ok,
          hmr, bind_ok, hacc_idx, bind_ok, hnxt, bind_ok, hmut, bind_ok_prod]
      · exact hloop
    · intro j hj hltj
      have h1 := hpre j hj (by omega)
      have hne : j ≠ s.val := by omega
      have h2 : acc1.val[j]'(by rw [acc1.property]; exact hj) = acc.val[j]'(by rw [acc.property]; exact hj) := by
        simp [acc1, hback_acc, List.getElem_set_ne (Ne.symm hne)]
      rw [h1, h2]
    · intro j hj hge
      by_cases hjeq : j = s.val
      · subst hjeq
        have h1 := hpre s.val hj (by omega)
        have h2 : acc1.val[s.val]'(by rw [acc1.property]; exact hj) = nxt := by
          simp [acc1, hback_acc, acc.property, hj]
        dsimp only; rw [h1, h2]
        refine ⟨by nlinarith, by nlinarith, ?_⟩
        rw [hnxt_val]; push_cast; rw [hmr_eq, hwide_val]; push_cast
        rw [hxi_eq, hyi_eq]; rfl
      · have hne : j ≠ s.val := hjeq
        have hp := hpost j hj (by omega)
        have h2 : acc1.val[j]'(by rw [acc1.property]; exact hj) = acc.val[j]'(by rw [acc.property]; exact hj) := by
          simp [acc1, hback_acc, List.getElem_set_ne (Ne.symm hne)]
        dsimp only at hp ⊢; rw [h2] at hp; exact hp

private theorem dot_minus_portable_r2_loop_spec :
    ∀ (rem : Nat) (s : Usize) (acc : Std.Array I32 256#usize),
      s.val + rem = 256 →
      ∃ acc' : Std.Array I32 256#usize,
        ml_dsa.ntt.dot_minus_portable_loop4 { start := s, «end» := 256#usize } acc = ok acc' ∧
        (∀ (j : Nat) (hj : j < 256), j < s.val →
          acc'.val[j]'(by rw [acc'.property]; exact hj) = acc.val[j]'(by rw [acc.property]; exact hj)) ∧
        (∀ (j : Nat) (hj : j < 256), s.val ≤ j →
          let prev := acc.val[j]'(by rw [acc.property]; exact hj)
          let cur := acc'.val[j]'(by rw [acc'.property]; exact hj);
          -Q_INT ≤ cur.val ∧ cur.val < Q_INT ∧
          ((cur.val : Int) : MLDSA.Coeff) = ((prev.val : Int) : MLDSA.Coeff) * R_ZMOD) := by
  intro rem
  induction rem with
  | zero =>
    intro s acc hsum
    have hge : ¬(s < 256#usize) := by
      scalar_tac
    refine ⟨acc, ?_, fun _ _ _ => rfl, fun j hj hle => by omega⟩
    unfold ml_dsa.ntt.dot_minus_portable_loop4
    apply loop_step_done
    dsimp only; unfold ml_dsa.ntt.dot_minus_portable_loop4.body
    unfold Aeneas.Std.Mono.range_next_usize
    simp [hge, bind_ok]
  | succ rem ih =>
    intro s acc hsum
    have hlt : s < 256#usize := (by scalar_tac)
    have hs_lt : s.val < 256 := by omega
    have hs1_ok : ∃ s1 : Usize, s + 1#usize = ok s1 ∧ s1.val = s.val + 1 := by
      have hwp : s + 1#usize ⦃ r => r.val = s.val + 1 ⦄ := by step; scalar_tac
      exact of_wp hwp
    obtain ⟨s1, hs1, hs1_val⟩ := hs1_ok
    have hacc_idx := array_idx_ok acc s hs_lt
    set prev := acc.val[s.val]'(by rw [acc.property]; exact hs_lt)
    let r2 : I32 := 2365951#i32
    let r2q : I32 := 2145647103#i32
    have hr2_qinv_bv : r2q.bv = r2.bv * QINV_I32.bv := by decide
    obtain ⟨nxt, hnxt_lane, hnxt_lo, hnxt_hi, hnxt_eq⟩ :=
      fqmul_lane_inv_spec prev r2 r2q hr2_qinv_bv (by decide)
    have hnxt : module_lattice.montgomery.fqmul prev 2365951#i32 2145647103#i32 = ok nxt := by
      unfold module_lattice.montgomery.fqmul
      rw [montgomery_params_spec, bind_ok]; exact hnxt_lane
    obtain ⟨_, back_acc, hmut, hback_acc⟩ := array_idx_mut_ok acc s hs_lt
    let acc1 := back_acc nxt
    obtain ⟨acc', hloop, hpre, hpost⟩ := ih s1 acc1 (by omega)
    refine ⟨acc', ?_, ?_, ?_⟩
    · unfold ml_dsa.ntt.dot_minus_portable_loop4
      apply loop_step_cont (a' := ({ start := s1, «end» := 256#usize }, acc1))
      · dsimp only; unfold ml_dsa.ntt.dot_minus_portable_loop4.body
        unfold Aeneas.Std.Mono.range_next_usize
        rw [if_pos hlt, hs1, bind_ok, bind_ok_prod]; dsimp only
        rw [hacc_idx, bind_ok, portable_r2_spec.1, bind_ok, portable_r2_spec.2, bind_ok,
          hnxt, bind_ok, hmut, bind_ok_prod]
      · exact hloop
    · intro j hj hltj
      have h1 := hpre j hj (by omega)
      have hne : j ≠ s.val := by omega
      have h2 : acc1.val[j]'(by rw [acc1.property]; exact hj) = acc.val[j]'(by rw [acc.property]; exact hj) := by
        simp [acc1, hback_acc, List.getElem_set_ne (Ne.symm hne)]
      rw [h1, h2]
    · intro j hj hge
      by_cases hjeq : j = s.val
      · subst hjeq
        have h1 := hpre s.val hj (by omega)
        have h2 : acc1.val[s.val]'(by rw [acc1.property]; exact hj) = nxt := by
          simp [acc1, hback_acc, acc.property, hj]
        dsimp only; rw [h1, h2]
        refine ⟨by unfold Q_INT; omega, by unfold Q_INT; omega, ?_⟩
        rw [hnxt_eq]
        have hr2_val : (((2365951#i32).val : Int) : MLDSA.Coeff) = R_ZMOD ^ 2 := by
          change ((2365951 : Nat) : MLDSA.Coeff) = R_ZMOD ^ 2; exact r_zmod_sq_eq.symm
        rw [hr2_val, sq, mul_assoc, mul_assoc]
        have hr_ne : R_ZMOD ≠ 0 := by
          intro h0
          have := r_zmod_eq; rw [h0] at this
          have hval := congrArg ZMod.val this
          change 0 = 4193792 % 8380417 at hval
          omega
        rw [mul_inv_cancel₀ hr_ne, mul_one]
      · have hne : j ≠ s.val := hjeq
        have hp := hpost j hj (by omega)
        have h2 : acc1.val[j]'(by rw [acc1.property]; exact hj) = acc.val[j]'(by rw [acc.property]; exact hj) := by
          simp [acc1, hback_acc, List.getElem_set_ne (Ne.symm hne)]
        dsimp only at hp ⊢; rw [h2] at hp; exact hp

/-- **Portable `dot_minus` Refinement**:
`ml_dsa.ntt.dot_minus_portable a b minus_c minus_d` succeeds whenever `a.len = b.len < 256`
and all input polynomials are canonical, returns a canonical `NttPolynomial`, and computes
`(∑ k, a[k] * b[k]) - (match minus_c, minus_d with | some c, some d => c * d | _, _ => 0)`
coefficient-wise in `ZMod 8380417`. -/
theorem dot_minus_portable_spec
    (a b : Slice module_lattice.algebra.NttPolynomial)
    (minus_c minus_d : Option module_lattice.algebra.NttPolynomial)
    (hlen : a.val.length = b.val.length)
    (hlt256 : a.val.length < 256)
    (ha_can : ∀ (k : Nat) (hk : k < a.val.length), elemArrayCanonical (a.val[k]'hk))
    (hb_can : ∀ (k : Nat) (hk : k < b.val.length), elemArrayCanonical (b.val[k]'hk))
    (hc_can : ∀ c, minus_c = some c → elemArrayCanonical c)
    (hd_can : ∀ d, minus_d = some d → elemArrayCanonical d) :
    ∃ out : module_lattice.algebra.NttPolynomial,
      ml_dsa.ntt.dot_minus_portable a b minus_c minus_d = ok out ∧
      elemArrayCanonical out ∧
      ∀ i : Fin 256, elemArrayToCoeffs out i =
        (∑ idx ∈ Finset.range a.val.length,
          if h : idx < a.val.length then
            elemArrayToCoeffs (a.val[idx]'h) i * elemArrayToCoeffs (b.val[idx]'(by omega)) i
          else 0) -
        (match minus_c, minus_d with
         | some c, some d => elemArrayToCoeffs c i * elemArrayToCoeffs d i
         | _, _ => 0) := by
  unfold ml_dsa.ntt.dot_minus_portable
  have hlen_eq : Slice.len a = Slice.len b := UScalar.eq_of_val_eq (by simp [Slice.len, hlen])
  simp only [if_pos hlen_eq, bind_ok]
  rw [pointwise_max_terms_spec, bind_ok]
  have hlt_u : Slice.len a < 256#usize := (by scalar_tac)
  simp only [hlt_u, decide_true, massert, ↓reduceIte, bind_ok]
  unfold Aeneas.Std.Mono.range_into_iter
  rw [bind_ok]
  obtain ⟨acc1, hloop0, hinv1⟩ := dot_minus_portable_outer_spec a b hlen hlt256 ha_can hb_can
    a.val.length 0#usize (Array.repeat 256#usize 0#i32) (by simp) (fun j hj => by
      have h0 : ((Array.repeat 256#usize 0#i32).val[j]'(by rw [(Array.repeat 256#usize 0#i32).property]; exact hj)).val = 0 := by
        have hval : (Array.repeat 256#usize 0#i32).val[j]'(by rw [(Array.repeat 256#usize 0#i32).property]; exact hj) = 0#i32 := by
          simp only [Array.repeat_val]; exact List.getElem_replicate _
        rw [hval]; rfl
      rw [h0]; simp)
  rw [hloop0, bind_ok]
  have hloop1_eq : ml_dsa.ntt.dot_minus_portable_loop1 = ml_dsa.ntt.dot_minus_portable_loop4 := rfl
  have hloop2_eq : ml_dsa.ntt.dot_minus_portable_loop2 = ml_dsa.ntt.dot_minus_portable_loop4 := rfl
  have hr_ne : R_ZMOD ≠ 0 := by
    intro h0
    have := r_zmod_eq; rw [h0] at this
    have hval := congrArg ZMod.val this
    change 0 = 4193792 % 8380417 at hval
    omega
  cases minus_c with
  | none =>
    simp only [bind_ok]
    obtain ⟨acc2, hloop4, _, hpost4⟩ := dot_minus_portable_r2_loop_spec 256 0#usize acc1 (by decide)
    rw [hloop1_eq, hloop4, bind_ok]
    obtain ⟨out, hout, hout_spec⟩ := canonicalize_spec acc2 (fun j hj => by
      have hp := hpost4 j hj (Nat.zero_le _)
      exact ⟨hp.1, hp.2.1⟩)
    rw [hout, bind_ok]; unfold module_lattice.algebra.NttPolynomialBaseField.new
    refine ⟨out, rfl, fun j hj => (hout_spec j hj).1, fun i => ?_⟩
    unfold elemArrayToCoeffs
    rw [(hout_spec i.val i.isLt).2, (hpost4 i.val i.isLt (Nat.zero_le _)).2.2, (hinv1 i.val i.isLt).2.2]
    rw [mul_assoc, inv_mul_cancel₀ hr_ne, mul_one, sub_zero]; rfl
  | some c =>
    cases minus_d with
    | none =>
      simp only [bind_ok]
      obtain ⟨acc2, hloop4, _, hpost4⟩ := dot_minus_portable_r2_loop_spec 256 0#usize acc1 (by decide)
      rw [hloop2_eq, hloop4, bind_ok]
      obtain ⟨out, hout, hout_spec⟩ := canonicalize_spec acc2 (fun j hj => by
        have hp := hpost4 j hj (Nat.zero_le _)
        exact ⟨hp.1, hp.2.1⟩)
      rw [hout, bind_ok]; unfold module_lattice.algebra.NttPolynomialBaseField.new
      refine ⟨out, rfl, fun j hj => (hout_spec j hj).1, fun i => ?_⟩
      unfold elemArrayToCoeffs
      rw [(hout_spec i.val i.isLt).2, (hpost4 i.val i.isLt (Nat.zero_le _)).2.2, (hinv1 i.val i.isLt).2.2]
      rw [mul_assoc, inv_mul_cancel₀ hr_ne, mul_one, sub_zero]; rfl
    | some d =>
      simp only [bind_ok]
      obtain ⟨acc2, hloop3, _, hpost3⟩ := dot_minus_portable_sub_spec c d
        (hc_can c rfl) (hd_can d rfl) (a.val.length : Int) (by omega)
        (by unfold Q_INT; omega) 256 0#usize acc1 (by decide)
        (fun j hj _ => ⟨(hinv1 j hj).1, (hinv1 j hj).2.1⟩)
      rw [hloop3, bind_ok]
      obtain ⟨acc3, hloop4, _, hpost4⟩ := dot_minus_portable_r2_loop_spec 256 0#usize acc2 (by decide)
      rw [hloop4, bind_ok]
      obtain ⟨out, hout, hout_spec⟩ := canonicalize_spec acc3 (fun j hj => by
        have hp := hpost4 j hj (Nat.zero_le _)
        exact ⟨hp.1, hp.2.1⟩)
      rw [hout, bind_ok]; unfold module_lattice.algebra.NttPolynomialBaseField.new
      refine ⟨out, rfl, fun j hj => (hout_spec j hj).1, fun i => ?_⟩
      unfold elemArrayToCoeffs
      rw [(hout_spec i.val i.isLt).2, (hpost4 i.val i.isLt (Nat.zero_le _)).2.2,
        (hpost3 i.val i.isLt (Nat.zero_le _)).2.2, (hinv1 i.val i.isLt).2.2]
      rw [sub_mul, mul_assoc, inv_mul_cancel₀ hr_ne, mul_one, mul_assoc, inv_mul_cancel₀ hr_ne, mul_one]; rfl

end MlDsaExtracted.NttPortableSpec
