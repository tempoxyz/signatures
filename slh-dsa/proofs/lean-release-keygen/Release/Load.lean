import Release.Funs
import Release.Wire

namespace SlhKeygenRelease.Lanes
open Aeneas Aeneas.Std Result slh_dsa_gate_b.slh_dsa.hashes.shake SlhKeygenRelease.Wire
open Spec.Fips205
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

/-- Every complete word of a SHAKE-128s seed, node or address is read in
little-endian order. A four-word buffer retains any unused suffix. -/
theorem load_refines_fips205 (bs : Slice U8) (words : Slice U64)
    (hb : bs.val.length = 16 ∨ bs.val.length = 32)
    (hw : words.val.length = bs.val.length / 8 ∨ words.val.length = 4) :
    ∃ out, load bs words = ok out ∧ out.val.length = words.val.length ∧
      ∀ i (hi : i < out.val.length),
        (out.val[i]).val = if i < bs.val.length / 8 then
          Spec.Fips205.toInt (((Wire.bytes bs).drop (8*i)).take 8).reverse
        else (words.val[i]?.getD 0#u64).val := by
  have wp : ∀ {α : Type} {r : Result α} {p : α → Prop}, Aeneas.Std.WP.spec r p →
      ∃ v, r = ok v ∧ p v := by
    intro α r p h
    cases r with
    | ret v => exact ⟨v, rfl, (Aeneas.Std.WP.spec_ok v).mp h⟩
    | vis ev k => exact False.elim ((Aeneas.Std.WP.spec_vis ev k).mp h)
    | div => exact False.elim (Aeneas.Std.WP.spec_div.mp h)
  have word (a : Array U8 8#usize) :
      (core.num.U64.from_le_bytes a).val = toInt (a.val.map byte).reverse := by
    have le (l : List U8) :
        (BitVec.fromLEBytes (l.map U8.bv)).toNat = toInt (l.map byte).reverse := by
      induction l with
      | nil => rfl
      | cons b bs ih =>
        change (BitVec.fromLEBytes (b.bv :: bs.map U8.bv)).toNat = _
        simp only [List.map_cons, List.reverse_cons, BitVec.fromLEBytes, BitVec.toNat_or,
          BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, List.length_cons]
        have h := (BitVec.fromLEBytes (bs.map U8.bv)).isLt
        have hb := b.bv.isLt
        have ht : (BitVec.fromLEBytes (bs.map U8.bv)).toNat * 256 <
            2 ^ (8 * ((bs.map U8.bv).length + 1)) := by
          rw [Nat.mul_add, Nat.pow_add]; norm_num; simp at h; omega
        have hb' : b.bv.toNat < 2 ^ (8 * ((bs.map U8.bv).length + 1)) :=
          lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega))
        have hbs : (BitVec.fromLEBytes (bs.map U8.bv)).toNat <
            2 ^ (8 * ((bs.map U8.bv).length + 1)) := by omega
        rw [Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt hbs,
          Nat.mod_eq_of_lt (by simpa [Nat.shiftLeft_eq] using ht), Nat.or_comm,
          ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq, ih]
        simp only [toInt, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.mul_comm, byte]
        rfl
    unfold core.num.U64.from_le_bytes
    simpa [UScalar.val] using le a.val
  let goal (i : Nat) := Spec.Fips205.toInt (((Wire.bytes bs).drop (8*i)).take 8).reverse
  have read (buf : Slice U64) (hl : buf.val.length = words.val.length)
      (i j n : Usize) (hi : i.val < n.val) (hn : n.val = bs.val.length / 8)
      (hj : j.val = i.val + 1) :
      ∃ r, load_loop.body bs {start := i, «end» := n} buf = ok r ∧
        ∃ (b : Slice U64) (w : U64), r = .cont ({start := j, «end» := n}, b) ∧
          b.val = buf.val.set i.val w ∧ w.val = goal i.val := by
    apply wp
    unfold load_loop.body
    obtain ⟨k, hk, hkv⟩ := range_next_lt i n hi
    have hkj : k = j := UScalar.eq_of_val_eq (by omega)
    obtain ⟨o, ho, hov⟩ := wrapping_mul_ok i 8#usize (by scalar_tac)
    have pair {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
        (do let (x, y) ← (ok (a, b) : Result (α × β)); f x y) = f a b := by
      rw [bind_ok]; rfl
    rw [hk, hkj, pair]
    simp only [lift, bind_ok, ho]
    have off (k : Usize) (h : k.val ≤ 7) : (o.wrapping_add k).val = o.val + k.val := by
      obtain ⟨_, he, hv⟩ := wrapping_add_ok o k (by scalar_tac)
      rw [he, hv]
    step*
    · change i.val < buf.val.length; omega
    refine ⟨_, core.num.U64.from_le_bytes (Array.make 8#usize [i1, i3, i5, i7, i9, i11, i13, i15]),
      rfl, ?_, ?_⟩
    · rw [index_mut_usize_back_post]; simp
    rw [word]
    have h8 : (bs.val.drop o.val).take 8 = [i1, i3, i5, i7, i9, i11, i13, i15] := by
      have ho8 : o.val + 8 ≤ bs.val.length := by simp at hov; omega
      apply List.ext_getElem
      · simp; omega
      intro q hq hq'
      rw [List.getElem_take, List.getElem_drop]
      simp only [List.length_cons, List.length_nil] at hq'
      have qcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
      rcases qcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [i1_post, i3_post, i5_post, i7_post, i9_post, i11_post, i13_post, i15_post,
          off 1#usize (by decide), off 2#usize (by decide), off 3#usize (by decide),
          off 4#usize (by decide), off 5#usize (by decide), off 6#usize (by decide), off 7#usize (by decide)]
    simp only [goal, Wire.bytes, Array.make, Array.from_val, ← h8, hov, List.map_drop,
      List.map_take, Nat.mul_comm i.val, show (8#usize).val = 8 from rfl]
  obtain ⟨n, hn, hnv⟩ := wp (r := Slice.len bs / 8#usize)
    (p := fun x => x.val = bs.val.length / 8) (by step; simp [Slice.len] at *; omega)
  have hm : core.cmp.impls.OrdUsize.min (Slice.len words) n = n := by
    unfold core.cmp.impls.OrdUsize.min
    have h : n ≤ Slice.len words := by
      change n.val ≤ (Slice.len words).val
      simp [Slice.len]; omega
    simp; intro hle; apply UScalar.eq_of_val_eq; simp; omega
  unfold load
  dsimp only
  rw [hn, bind_ok, hm]
  simp only [Mono.range_into_iter, lift, bind_ok]
  let inv (i : Nat) (w : Slice U64) := w.val.length = words.val.length ∧
    ∀ k (hk : k < w.val.length), w.val[k].val =
      if k < i then goal k else (words.val[k]?.getD 0#u64).val
  have go (rem : Nat) (i : Usize) (buf : Slice U64) (hr : i.val + rem = n.val) (h : inv i.val buf) :
      ∃ out, load_loop {start := i, «end» := n} bs buf = ok out ∧ inv n.val out := by
    induction rem generalizing i buf with
    | zero =>
      have eq : i = n := UScalar.eq_of_val_eq (by omega)
      subst i
      refine ⟨buf, ?_, h⟩
      have done : load_loop.body bs {start := n, «end» := n} buf = ok (.done buf) := by
        rw [load_loop.body, range_next_ge n n (by simp), bind_ok]
        rfl
      unfold load_loop
      rw [loop.eq_1]; dsimp only; rw [done, bind_ok]
    | succ rem ih =>
      obtain ⟨j, _, hj⟩ := range_next_lt i n (by omega)
      obtain ⟨r, he, next, w, rfl, hnext, hwv⟩ := read buf h.1 i j n (by omega) hnv hj
      have hnextinv : inv j.val next := by
        obtain ⟨hlen, hv⟩ := h
        refine ⟨by simp [hnext, hlen], ?_⟩
        intro k hk
        have hk' : k < buf.val.length := by simpa [hnext] using hk
        simp only [hnext]
        by_cases heq : k = i.val
        · subst k; simp [hwv, hj]
        · rw [List.getElem_set_ne (by omega), hv k hk']
          have hkij : (k < i.val) = (k < j.val) := by apply propext; omega
          simp only [hkij]
      obtain ⟨out, hout, hv⟩ := ih j next (by omega) hnextinv
      refine ⟨out, ?_, hv⟩
      unfold load_loop at hout ⊢
      rw [loop.eq_1]; dsimp only; rw [he, bind_ok]; exact hout
  have init : inv (0#usize).val words := by
    refine ⟨rfl, ?_⟩
    intro k hk
    simp [List.getElem?_eq_getElem hk]
  obtain ⟨out, hout, hlen, hv⟩ := go n.val 0#usize words (by simp) init
  refine ⟨out, hout, hlen, ?_⟩
  intro i hi
  rw [← hnv]
  exact hv i hi
end SlhKeygenRelease.Lanes
