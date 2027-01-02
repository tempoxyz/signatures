import Release.Template
import Release.Wire

namespace SlhKeygenRelease.Lanes
open Aeneas Aeneas.Std Result slh_dsa_gate_b.slh_dsa.hashes.shake
open SlhKeygenRelease.Wire
open Spec.Keccak Spec.Fips205
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

/-- Only the first 128 bits of the final state are returned. -/
def firstTwo (s : State) : Slice U64 := Slice.from [⟨s.l0⟩, ⟨s.l1⟩] (by scalar_tac)

/-- Serialize the specification's final SHAKE state with the production
writer. The T input may span any number of rate blocks. -/
theorem store_t_refines_fips205 (seed : Bytes) (a : Adrs) (msg : Bytes) (dst : Slice U8)
    (hlen : dst.val.length = 16) :
    ∃ out, store (firstTwo (finalize 136 31 (absorb 136 (seed ++ a.bytes ++ msg)))) dst = ok out ∧
      Wire.bytes out = Spec.Fips205.T shake_128s seed a msg := by
  let s := finalize 136 31 (absorb 136 (seed ++ a.bytes ++ msg))
  have squeezeBytes (s : State) :
      ((core.num.U64.to_le_bytes ⟨s.l0⟩).val ++
       (core.num.U64.to_le_bytes ⟨s.l1⟩).val).map byte = squeeze 136 s 0 16 := by
    simp only [core.num.U64.to_le_bytes, Std.Array.from_val, List.map_append, List.map_map]
    simp [BitVec.toLEBytes, byte, squeeze, extractByte, State.get]
    repeat' apply And.intro
    all_goals
      apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_ofNat']
      simp only [UInt8.toNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.reducePow]
    all_goals omega
  suffices ∀ s : State, ∃ out, store (firstTwo s) dst = ok out ∧
      out.val = (core.num.U64.to_le_bytes ⟨s.l0⟩).val ++ (core.num.U64.to_le_bytes ⟨s.l1⟩).val by
    obtain ⟨out, ho, he⟩ := this s
    refine ⟨out, ho, ?_⟩
    unfold Wire.bytes
    rw [he, squeezeBytes]
    rfl
  intro s
  have pair {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
      (do let (x, y) ← (ok (a, b) : Result (α × β)); f x y) = f a b := by
    rw [bind_ok]; rfl
  have wp : ∀ {α : Type} {r : Result α} {p : α → Prop}, Aeneas.Std.WP.spec r p →
      ∃ v, r = ok v ∧ p v := by
    intro α r p h
    cases r with
    | ret v => exact ⟨v, rfl, (Aeneas.Std.WP.spec_ok v).mp h⟩
    | vis ev k => exact False.elim ((Aeneas.Std.WP.spec_vis ev k).mp h)
    | div => exact False.elim (Aeneas.Std.WP.spec_div.mp h)
  have write (buf : Slice U8) (hb : buf.val.length = 16) (i j o p : Usize)
      (hi : i.val < 2) (hj : j.val = i.val + 1) (ho : o.val = i.val * 8) (hp : p.val = o.val + 8) :
      ∃ b, store_loop.body (firstTwo s) {start := i, «end» := 2#usize} buf =
          ok (.cont ({start := j, «end» := 2#usize}, b)) ∧
        b.val = buf.val.take o.val ++
          (core.num.U64.to_le_bytes ((firstTwo s).val[i.val]'(by simp [firstTwo, Slice.from_val, hi]))).val ++
          buf.val.drop p.val := by
    suffices ∃ r, store_loop.body (firstTwo s) {start := i, «end» := 2#usize} buf = ok r ∧
        ∃ b : Slice U8, r = .cont ({start := j, «end» := 2#usize}, b) ∧
        b.val = buf.val.take o.val ++
          (core.num.U64.to_le_bytes ((firstTwo s).val[i.val]'(by simp [firstTwo, Slice.from_val, hi]))).val ++
          buf.val.drop p.val by
      obtain ⟨r, hr, b, rfl, he⟩ := this
      exact ⟨b, hr, he⟩
    apply wp
    unfold store_loop.body
    obtain ⟨k, hk, hkv⟩ := range_next_lt i 2#usize hi
    have hkj : k = j := UScalar.eq_of_val_eq (by omega)
    obtain ⟨u, hu, huv⟩ := wrapping_mul_ok i 8#usize (by scalar_tac)
    have huo : u = o := UScalar.eq_of_val_eq (by simp at huv; omega)
    obtain ⟨v, hv, hvv⟩ := wrapping_add_ok o 8#usize (by scalar_tac)
    have hvp : v = p := UScalar.eq_of_val_eq (by simp at hvv; omega)
    rw [hk, hkj, pair]
    simp only [lift, bind_ok, hu, huo, hv, hvp]
    unfold Mono.slice_index_mut_range Mono.slice_copy_from_slice
    have hw : (firstTwo s).val.length = 2 := by simp [firstTwo, Slice.from_val]
    step*
    refine ⟨_, rfl, ?_⟩
    rw [s_post2, s2_post, i2_post]
    have hm : min 8 (buf.val.length - o.val) = 8 := by omega
    simp [Array.to_slice, Slice.from_val, List.setSlice!, hp, hm]
  obtain ⟨b, hb, be⟩ := write dst hlen 0#usize 1#usize 0#usize 8#usize (by decide) rfl rfl rfl
  have blen : b.val.length = 16 := by simp [be, hlen]
  obtain ⟨c, hc, ce⟩ := write b blen 1#usize 2#usize 8#usize 16#usize (by decide) rfl rfl rfl
  refine ⟨c, ?_, ?_⟩
  · unfold store
    have h1 : Slice.len (firstTwo s) = 2#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, firstTwo, Slice.from_val]
    have h2 : Slice.len dst = 16#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, hlen]
    have hd : (16#usize / 8#usize : Result Usize) = ok 2#usize := by
      obtain ⟨x, he, hx⟩ := wp (r := 16#usize / 8#usize) (p := fun x => x.val = 2) (by step; omega)
      rw [he]; congr 1; exact UScalar.eq_of_val_eq hx
    rw [h1, h2]; dsimp only; rw [hd, bind_ok]
    have hmin : core.cmp.impls.OrdUsize.min 2#usize 2#usize = 2#usize := by
      simp [core.cmp.impls.OrdUsize.min]
    simp only [hmin, lift, Mono.range_into_iter, bind_ok, store_loop]
    rw [loop.eq_1]
    dsimp only
    rw [hb, bind_ok]
    dsimp only
    rw [loop.eq_1]
    dsimp only
    rw [hc, bind_ok]
    dsimp only
    rw [loop.eq_1]
    dsimp only
    have done : store_loop.body (firstTwo s) {start := 2#usize, «end» := 2#usize} c =
        ok (.done c) := by
      rw [store_loop.body, range_next_ge 2#usize 2#usize (by simp), pair]
    rw [done, bind_ok]
  · rw [ce, List.drop_eq_nil_of_le (by simp [blen]), be]
    simp [firstTwo, Slice.from_val]

/-- With FIPS 202 absorption and permutation between them, the two
production lane operations return exactly the FIPS 205 digest. -/
theorem template_store_refines_fips205 (seed : Bytes) (a : Adrs) (msg : Bytes) (dst : Slice U8)
    (hseed : seed.length = 16) (hmsg : msg.length = 16 ∨ msg.length = 32)
    (hlen : dst.val.length = 16) :
    ∃ t out, template (seedWords seed) 2#usize (if msg.length = 16 then 2#usize else 4#usize) = ok t ∧
      clearCapacity (lanes t) = lanes t ∧
      store (firstTwo (keccakF1600 ((a.bytes ++ msg).foldl (absorbByte 136) (lanes t, 16)).1))
        dst = ok out ∧
      Wire.bytes out = (if msg.length = 16 then Spec.Fips205.F shake_128s seed a msg
                        else Spec.Fips205.H shake_128s seed a msg) := by
  obtain ⟨t, ht, hcap, hp, _⟩ := template_refines_fips205 seed a msg hseed hmsg
  obtain ⟨out, ho, h⟩ := store_t_refines_fips205 seed a msg dst hlen
  refine ⟨t, out, ht, hcap, ?_, ?_⟩
  · rw [hp, ho]
  · rw [h]; split <;> rfl

end SlhKeygenRelease.Lanes
