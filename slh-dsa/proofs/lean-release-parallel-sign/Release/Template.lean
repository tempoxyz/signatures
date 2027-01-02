import Release.Parallel
import Spec.Fips205

namespace SlhSignRelease
open Aeneas Aeneas.Std Result slh_dsa_gate_b.slh_dsa.hashes.shake
open Spec.Keccak Spec.Fips205

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

/-- SHAKE-128s uses the first two little-endian lanes of the seed. -/
def seedWords (seed : Bytes) : Array U64 4#usize :=
  let s := (absorb 136 seed).1
  Array.make 4#usize [⟨s.l0⟩, ⟨s.l1⟩, 0#u64, 0#u64]

/-- The Aeneas array in Keccak lane order. -/
def lanes (s : Array U64 25#usize) : State :=
  let w := fun i : Fin 25 => (s.val[i.val]'(by rw [s.property]; exact i.isLt)).bv
  ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10, w 11, w 12,
   w 13, w 14, w 15, w 16, w 17, w 18, w 19, w 20, w 21, w 22, w 23, w 24⟩

/-- The specification continuation fills the address and message slots of
the pre-padded state, then permutes and squeezes exactly once. -/
def finish (t : Array U64 25#usize) (a : Adrs) (msg : Bytes) : Bytes :=
  let st := (a.bytes ++ msg).foldl (absorbByte 136) (lanes t, 16)
  squeeze 136 (keccakF1600 st.1) 0 16

theorem seedShape (bs : Bytes) (h : bs.length ≤ 16) :
    ∃ x y : Spec.Keccak.Lane, absorb 136 bs = (⟨x, y, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, bs.length) := by
  induction bs using List.reverseRecOn with
  | nil => exact ⟨0, 0, rfl⟩
  | append_singleton bs b ih =>
    simp only [List.length_append, List.length_singleton] at h ⊢
    obtain ⟨x, y, e⟩ := ih (by omega)
    unfold absorb at e ⊢
    rw [List.foldl_append, e, List.foldl_cons, List.foldl_nil]
    simp only [absorbByte, show bs.length + 1 ≠ 136 by omega, ↓reduceIte, xorByte]
    rcases show bs.length / 8 = 0 ∨ bs.length / 8 = 1 by omega with h | h <;>
      rw [h] <;> exact ⟨_, _, rfl⟩

theorem template_shape (seed msg : Bytes) (hseed : seed.length = 16)
    (hmsg : msg.length = 16 ∨ msg.length = 32) :
    ∃ t, template (seedWords seed) 2#usize
        (if msg.length = 16 then 2#usize else 4#usize) = ok t ∧
        lanes t = xorByte (xorByte (absorb 136 seed).1 (48 + msg.length) 31) 135 128 := by
  let pad (n : Nat) (s : State) := xorByte (xorByte s n 31) 135 128
  obtain ⟨x, y, e⟩ := seedShape seed (by omega)
  rw [hseed] at e
  have ht : ∃ t, template (seedWords seed) 2#usize
        (if msg.length = 16 then 2#usize else 4#usize) = ok t ∧
        lanes t = pad (48 + msg.length) (absorb 136 seed).1 := by
    have wp : ∀ {α : Type} {r : Result α} {p : α → Prop}, Aeneas.Std.WP.spec r p →
        ∃ v, r = ok v ∧ p v := by
      intro α r p h
      cases r with
      | ret v => exact ⟨v, rfl, (Aeneas.Std.WP.spec_ok v).mp h⟩
      | vis ev k => exact False.elim ((Aeneas.Std.WP.spec_vis ev k).mp h)
      | div => exact False.elim (Aeneas.Std.WP.spec_div.mp h)
    unfold template ADRS RATE seedWords
    rw [e]
    apply wp
    unfold Mono.array_index_mut_range_to Mono.array_index_range_to Mono.slice_index_mut_range_to
      Mono.slice_index_range_to Mono.slice_copy_from_slice Array.to_slice_mut
    have hd : (slh_dsa_gate_b.Aeneas.Std.Mono.ha_default : Result (Array U64 25#usize)) =
        ok (Array.repeat 25#usize 0#u64) := by
      simp [slh_dsa_gate_b.Aeneas.Std.Mono.ha_default, Mono.ha_default, Mono.MonoDefault.default]
    simp only [hd, bind_ok, lift]
    step as ⟨pair, hdst, hlen, hback⟩
    rcases pair with ⟨dst, back⟩
    dsimp only at hdst hlen hback ⊢
    have hs : Usize.wrapping_sub 17#usize 1#usize = 16#usize := by
      apply UScalar.eq_of_val_eq; simp [UScalar.size_def]
      rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
    have ha : (Usize.wrapping_add 2#usize 4#usize).wrapping_add
        (if msg.length = 16 then 2#usize else 4#usize) =
        (if msg.length = 16 then 8#usize else 10#usize) := by
      split <;> apply UScalar.eq_of_val_eq <;> simp [UScalar.size_def] <;>
        rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
    rw [ha, hs]
    rcases hmsg with hm | hm <;> simp [hm] <;> step* <;>
      rw [index_mut_usize_back1_post, i4_post, index_mut_usize_back_post, s2_post]
    · trans lanes (Array.make 25#usize [⟨x⟩, ⟨y⟩, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64,
        31#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64,
        9223372036854775808#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64])
      · apply congrArg lanes
        apply Std.Array.ext
        simp [Array.from_slice, hback, s1_post, Array.to_slice, Slice.from_val, Array.repeat,
          Array.make, Array.from_val, List.setSlice!, List.slice]
        rfl
      · simp only [lanes, Array.make, Array.from_val, pad, xorByte, State.set, State.get]
        rfl
    · trans lanes (Array.make 25#usize [⟨x⟩, ⟨y⟩, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64,
        0#u64, 0#u64, 31#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64,
        9223372036854775808#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64])
      · apply congrArg lanes
        apply Std.Array.ext
        simp [Array.from_slice, hback, s1_post, Array.to_slice, Slice.from_val, Array.repeat,
          Array.make, Array.from_val, List.setSlice!, List.slice]
        rfl
      · simp only [lanes, Array.make, Array.from_val, pad, xorByte, State.set, State.get]
        rfl
  exact ht

/-- The production SHAKE template places both padding bytes exactly where
FIPS 205 F and H require them, for every seed, address and message. -/
theorem template_refines_fips205 (seed : Bytes) (a : Adrs) (msg : Bytes)
    (hseed : seed.length = 16) (hmsg : msg.length = 16 ∨ msg.length = 32) :
    ∃ t, template (seedWords seed) 2#usize (if msg.length = 16 then 2#usize else 4#usize) = ok t ∧
      clearCapacity (lanes t) = lanes t ∧
      keccakF1600 ((a.bytes ++ msg).foldl (absorbByte 136) (lanes t, 16)).1 =
        finalize 136 31 (absorb 136 (seed ++ a.bytes ++ msg)) ∧
      finish t a msg = (if msg.length = 16 then Spec.Fips205.F shake_128s seed a msg
                        else Spec.Fips205.H shake_128s seed a msg) := by
  let pad (n : Nat) (s : State) := xorByte (xorByte s n 31) 135 128
  have commute (s : State) (n i : Nat) (hn : n = 64 ∨ n = 80) (hi : i < n) (b : UInt8) :
      xorByte (pad n s) i b = pad n (xorByte s i b) := by
    unfold pad xorByte
    rcases hn with rfl | rfl
    · have h : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨
          i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
      rcases h with h|h|h|h|h|h|h|h <;> rw [h] <;> rfl
    · have h : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨ i / 8 = 4 ∨
          i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 ∨ i / 8 = 8 ∨ i / 8 = 9 := by omega
      rcases h with h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> rfl
  have fill (n : Nat) (hn : n = 64 ∨ n = 80) (bs : Bytes) (s : State) (i : Nat)
      (hi : i + bs.length = n) :
      (bs.foldl (absorbByte 136) (pad n s, i)).1 =
        pad n (bs.foldl (absorbByte 136) (s, i)).1 ∧
      (bs.foldl (absorbByte 136) (s, i)).2 = n := by
    induction bs generalizing s i with
    | nil => simp_all only [List.length_nil, Nat.add_zero, List.foldl_nil, true_and]
    | cons b bs ih =>
      rw [List.length_cons] at hi
      simp only [List.foldl_cons, absorbByte, show i + 1 ≠ 136 by omega, ↓reduceIte]
      rw [commute s n i hn (by omega) b]
      exact ih _ _ (by omega)
  obtain ⟨x, y, e⟩ := seedShape seed (by omega)
  rw [hseed] at e
  have ht := template_shape seed msg hseed hmsg
  obtain ⟨t, ht, hl⟩ := ht
  change lanes t = pad (48 + msg.length) (absorb 136 seed).1 at hl
  refine ⟨t, ht, ?_, ?_⟩
  · rw [hl, e]
    rcases hmsg with h | h <;> rw [h] <;> rfl
  have haddr : a.bytes.length = 32 := by simp [Adrs.bytes, toByte]
  have hp := fill (48 + msg.length) (by omega) (a.bytes ++ msg) (absorb 136 seed).1 16
    (by rw [List.length_append, haddr]; omega)
  have eq : ((a.bytes ++ msg).foldl (absorbByte 136) (lanes t, 16)).1 =
      let st := absorb 136 (seed ++ a.bytes ++ msg)
      pad st.2 st.1 := by
    rw [hl, hp.1, List.append_assoc]
    unfold absorb
    conv => rhs; rw [List.foldl_append]
    unfold absorb at e hp
    rw [e] at hp ⊢
    dsimp only at hp ⊢
    rw [hp.2]
  dsimp only [finish]
  rw [eq]
  refine ⟨rfl, ?_⟩
  split <;> rfl

end SlhSignRelease
