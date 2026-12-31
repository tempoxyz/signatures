import SlhDsaGateB.Funs
import Spec.Fips205

/-! Seed loading and digest splitting for the SHAKE-128s extraction.
Adapted from the proofs in SlhDsaExtracted/{HashSuiteSpec,UtilSpec}, with
the index arithmetic and output bytes related directly to Spec.Fips205. -/

set_option maxHeartbeats 1000000
set_option linter.internalConstructors false

namespace SlhDsaGateB
open Aeneas Aeneas.Std Result ControlFlow
open slh_dsa_gate_b
open Spec.Fips205

def u8ToByte (x : Std.U8) : UInt8 := UInt8.ofBitVec x.bv
def bytes {n : Usize} (a : Array Std.U8 n) : Bytes := a.val.map u8ToByte

theorem of_wp {α : Type _} {e : Result α} {P : α → Prop}
    (h : Aeneas.Std.WP.spec e P) : ∃ x, e = ok x ∧ P x := by
  cases e with
  | ret x => exact ⟨x, rfl, (Aeneas.Std.WP.spec_ok x).mp h⟩
  | vis ev k => exact False.elim ((Aeneas.Std.WP.spec_vis ev k).mp h)
  | div => exact False.elim (Aeneas.Std.WP.spec_div.mp h)

theorem bind_ok_pair {α β γ : Type _} (x : α) (y : β) (f : α → β → Result γ) :
    (do let (a, b) ← (ok (x, y) : Result (α × β)); f a b) = f x y := by
  rw [bind_ok]; rfl

theorem slice_ext_val {α : Type _} {s t : Slice α} (h : s.val = t.val) : s = t := by
  apply Slice.ext_getElem
  · have := congrArg List.length h; simpa using this
  · intro i hi1 hi2
    have := congrArg (fun l => l[i]?) h
    rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at this
    exact Option.some.inj this

theorem loop_step_done {α β : Type _} {f : α → Result (ControlFlow α β)} {a : α} {b : β}
    (h : f a = ok (done b)) : loop f a = ok b := by
  rw [loop.eq_1, h, bind_ok]

theorem loop_step_cont {α β : Type _} {f : α → Result (ControlFlow α β)} {a a' : α} {b : β}
    (h : f a = ok (cont a')) (h2 : loop f a' = ok b) : loop f a = ok b := by
  rw [loop.eq_1, h, bind_ok]; exact h2

theorem range_next_usize_lt (a b : Usize) (h : a.val < b.val) :
    Aeneas.Std.Mono.range_next_usize { start := a, «end» := b } =
      ok (some a, { start := ⟨BitVec.ofNat System.Platform.numBits (a.val + 1)⟩, «end» := b }) := by
  unfold Aeneas.Std.Mono.range_next_usize
  rw [ite_eq_left (show a < b from h)]
  have hadd : (a + 1#usize : Result Usize) = ok ⟨BitVec.ofNat System.Platform.numBits (a.val + 1)⟩ := by
    change UScalar.add a 1#usize = ok _
    unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt ofOption UScalar.check_bounds
    have hcb : decide (a.val + (1#usize).val < 2 ^ UScalarTy.Usize.numBits) = true := by
      simp only [decide_eq_true_eq]
      have hb : b.val < 2 ^ UScalarTy.Usize.numBits := b.hBounds
      have h1 : (1#usize).val = 1 := rfl
      omega
    rw [dite_eq_left hcb]; dsimp only
    congr 1; apply UScalar.eq_of_val_eq
    simp only [UScalar.ofNatCore_val_eq]
    have h1 : (1#usize).val = 1 := rfl
    have hlt_nb : a.val + 1 < 2 ^ System.Platform.numBits := by
      have hb : b.val < 2 ^ System.Platform.numBits := b.hBounds; omega
    change a.val + (1#usize).val = (BitVec.ofNat System.Platform.numBits (a.val + 1)).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_nb, h1]
  rw [hadd, bind_ok]

theorem range_next_usize_ge (a b : Usize) (h : b.val ≤ a.val) :
    Aeneas.Std.Mono.range_next_usize { start := a, «end» := b } =
      ok (none, { start := a, «end» := b }) := by
  unfold Aeneas.Std.Mono.range_next_usize
  rw [ite_eq_right (show ¬ (a < b) by change ¬ (a.val < b.val); omega)]

def u64FromLe8 (bs : List Std.U8) (off : Nat) (h : off + 8 ≤ bs.length) : Std.U64 :=
  core.num.U64.from_le_bytes (Array.make 8#usize [
    bs[off]'(by omega), bs[off + 1]'(by omega), bs[off + 2]'(by omega), bs[off + 3]'(by omega),
    bs[off + 4]'(by omega), bs[off + 5]'(by omega), bs[off + 6]'(by omega), bs[off + 7]'(by omega)
  ])

private def LoadedSeed (pk_seed : Array Std.U8 16#usize) (ht : slh_dsa.hashes.shake.Shake) : Prop :=
  ht.pk_seed.val = [
    u64FromLe8 pk_seed.val 0 (by rw [pk_seed.property]; decide),
    u64FromLe8 pk_seed.val 8 (by rw [pk_seed.property]; decide),
    0#u64, 0#u64
  ]

/-- Include the actual initialized suite, not arbitrary states that merely
have the right seed but possibly unrelated precomputed templates. -/
def ShakeSuiteInv (pk : Array Std.U8 16#usize) (ht : slh_dsa.hashes.shake.Shake) : Prop :=
  slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.new_from_pk_seed pk = ok ht ∧
  LoadedSeed pk ht

@[local step] private theorem mutable_prefix {n : Usize} (a : Array U64 n)
    (r : core.ops.range.RangeTo Usize) (h : r.end.val ≤ n.val) :
    Aeneas.Std.Mono.array_index_mut_range_to a r
      ⦃ (s : Slice U64) (_ : Slice U64 → Array U64 n) => s.length = r.end.val ⦄ := by
  unfold Aeneas.Std.Mono.array_index_mut_range_to Aeneas.Std.Mono.slice_index_mut_range_to
    Array.to_slice_mut
  step; assumption

theorem new_from_pk_seed_spec (pk_seed : Array Std.U8 16#usize) :
    ∃ ht : slh_dsa.hashes.shake.Shake,
      slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.new_from_pk_seed pk_seed = ok ht ∧
      ShakeSuiteInv pk_seed ht := by
  suffices ∃ ht, slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.new_from_pk_seed pk_seed = ok ht ∧
      LoadedSeed pk_seed ht by
    obtain ⟨ht, hs, h⟩ := this
    exact ⟨ht, hs, hs, h⟩
  unfold slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.new_from_pk_seed
    slh_dsa.verifying_key.PkSeed.Insts.CoreConvertAsRefSliceU8.as_ref
    ArrayU816.Insts.CoreConvertAsRefSliceU8.as_ref
    lift Array.to_slice_mut keccak.Keccak.new keccak.Keccak.Insts.CoreDefaultDefault.default
  rw [bind_ok, bind_ok_pair]
  set w0 := u64FromLe8 pk_seed.val 0 (by rw [pk_seed.property]; decide)
  set w1 := u64FromLe8 pk_seed.val 8 (by rw [pk_seed.property]; decide)
  have hload : slh_dsa.hashes.shake.load (Array.to_slice pk_seed)
      (Array.to_slice (Array.repeat 4#usize 0#u64)) =
      ok (Slice.from [w0, w1, 0#u64, 0#u64] (by scalar_tac)) := by
    unfold slh_dsa.hashes.shake.load
    have hlen1 : Slice.len (Array.to_slice (Array.repeat 4#usize 0#u64)) = 4#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Array.to_slice, Slice.from_val]
    have hlen2 : Slice.len (Array.to_slice pk_seed) = 16#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Array.to_slice, Slice.from_val, pk_seed.property]
    rw [hlen1, hlen2]; dsimp only
    have hdiv : (16#usize / 8#usize : Result Usize) = ok 2#usize := by
      obtain ⟨u, hu, huv⟩ := of_wp (e := 16#usize / 8#usize) (P := fun u => u.val = 2) (by step; omega)
      rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
    have hmin : core.cmp.impls.OrdUsize.min 4#usize 2#usize = 2#usize := by
      unfold core.cmp.impls.OrdUsize.min; simp
    rw [hdiv, bind_ok, hmin]; unfold lift Aeneas.Std.Mono.range_into_iter; rw [bind_ok, bind_ok]
    unfold slh_dsa.hashes.shake.load_loop
    have hidx : ∀ (k : Usize) (hk : k.val < 16),
        Slice.index_usize (Array.to_slice pk_seed) k = ok (pk_seed.val[k.val]'(by rw [pk_seed.property]; exact hk)) := fun k hk => by
      obtain ⟨u, hu, heq⟩ := of_wp (e := Slice.index_usize (Array.to_slice pk_seed) k)
        (P := fun u => u = pk_seed.val[k.val]'(by rw [pk_seed.property]; exact hk))
        (by step; simp [Array.to_slice, Slice.from_val] at *; assumption)
      rw [hu, heq]
    have hadd : ∀ (a b c : Usize), a.val + b.val = c.val → (a + b : Result Usize) = ok c := fun a b c h => by
      obtain ⟨u, hu, huv⟩ := of_wp (e := a + b) (P := fun u => u.val = a.val + b.val) (by step; omega)
      rw [hu]; congr 1; exact UScalar.eq_of_val_eq (by omega)
    apply loop_step_cont (a' := ({ start := 1#usize, «end» := 2#usize }, Slice.from [w0, 0#u64, 0#u64, 0#u64] (by scalar_tac)))
    · dsimp only; unfold slh_dsa.hashes.shake.load_loop.body
      rw [range_next_usize_lt 0#usize 2#usize (by decide), bind_ok_pair]; dsimp only
      have hmul0 : (0#usize * 8#usize : Result Usize) = ok 0#usize := by
        obtain ⟨u, hu, huv⟩ := of_wp (e := 0#usize * 8#usize) (P := fun u => u.val = 0) (by step; omega)
        rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
      rw [hmul0, bind_ok]
      rw [hidx 0#usize (by decide), bind_ok, hadd 0#usize 1#usize 1#usize rfl, bind_ok,
        hidx 1#usize (by decide), bind_ok, hadd 0#usize 2#usize 2#usize rfl, bind_ok,
        hidx 2#usize (by decide), bind_ok, hadd 0#usize 3#usize 3#usize rfl, bind_ok,
        hidx 3#usize (by decide), bind_ok, hadd 0#usize 4#usize 4#usize rfl, bind_ok,
        hidx 4#usize (by decide), bind_ok, hadd 0#usize 5#usize 5#usize rfl, bind_ok,
        hidx 5#usize (by decide), bind_ok, hadd 0#usize 6#usize 6#usize rfl, bind_ok,
        hidx 6#usize (by decide), bind_ok, hadd 0#usize 7#usize 7#usize rfl, bind_ok,
        hidx 7#usize (by decide), bind_ok]
      unfold lift; rw [bind_ok]
      obtain ⟨⟨_, wb⟩, hmut, hwb⟩ := of_wp (e := Slice.index_mut_usize (Array.to_slice (Array.repeat 4#usize 0#u64)) 0#usize)
        (P := fun q => ∀ x, (q.2 x).val = [x, 0#u64, 0#u64, 0#u64])
        (by step as ⟨_, _, hb⟩; rw [hb]; simp [Array.to_slice, Slice.from_val, Array.repeat, Array.from_val])
      rw [hmut, bind_ok_pair]
      congr 1; congr 1; apply Prod.ext
      · dsimp only; congr 1; apply UScalar.eq_of_val_eq
        change (BitVec.ofNat System.Platform.numBits (0 + 1)).toNat = 1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with hnb | hnb <;> rw [hnb] <;> decide)]
      · apply slice_ext_val; exact hwb w0
    · apply loop_step_cont (a' := ({ start := 2#usize, «end» := 2#usize }, Slice.from [w0, w1, 0#u64, 0#u64] (by scalar_tac)))
      · dsimp only; unfold slh_dsa.hashes.shake.load_loop.body
        rw [range_next_usize_lt 1#usize 2#usize (by decide), bind_ok_pair]; dsimp only
        have hmul1 : (1#usize * 8#usize : Result Usize) = ok 8#usize := by
          obtain ⟨u, hu, huv⟩ := of_wp (e := 1#usize * 8#usize) (P := fun u => u.val = 8) (by step; omega)
          rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
        rw [hmul1, bind_ok]
        rw [hidx 8#usize (by decide), bind_ok, hadd 8#usize 1#usize 9#usize rfl, bind_ok,
          hidx 9#usize (by decide), bind_ok, hadd 8#usize 2#usize 10#usize rfl, bind_ok,
          hidx 10#usize (by decide), bind_ok, hadd 8#usize 3#usize 11#usize rfl, bind_ok,
          hidx 11#usize (by decide), bind_ok, hadd 8#usize 4#usize 12#usize rfl, bind_ok,
          hidx 12#usize (by decide), bind_ok, hadd 8#usize 5#usize 13#usize rfl, bind_ok,
          hidx 13#usize (by decide), bind_ok, hadd 8#usize 6#usize 14#usize rfl, bind_ok,
          hidx 14#usize (by decide), bind_ok, hadd 8#usize 7#usize 15#usize rfl, bind_ok,
          hidx 15#usize (by decide), bind_ok]
        unfold lift; rw [bind_ok]
        obtain ⟨⟨_, wb⟩, hmut, hwb⟩ := of_wp (e := Slice.index_mut_usize (Slice.from [w0, 0#u64, 0#u64, 0#u64] (by scalar_tac)) 1#usize)
          (P := fun q => ∀ x, (q.2 x).val = [w0, x, 0#u64, 0#u64])
          (by step as ⟨_, _, hb⟩; rw [hb]; simp [Slice.from_val])
        rw [hmut, bind_ok_pair]
        congr 1; congr 1; apply Prod.ext
        · dsimp only; congr 1; apply UScalar.eq_of_val_eq
          change (BitVec.ofNat System.Platform.numBits (1 + 1)).toNat = 2
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with hnb | hnb <;> rw [hnb] <;> decide)]
        · apply slice_ext_val; exact hwb w1
      · apply loop_step_done; dsimp only; unfold slh_dsa.hashes.shake.load_loop.body
        rw [range_next_usize_ge 2#usize 2#usize (by decide), bind_ok_pair]
  rw [hload, bind_ok]
  dsimp only
  unfold typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE
    slh_dsa.hashes.shake.ADRS slh_dsa.hashes.shake.RATE
    Aeneas.Std.Mono.array_index_range_to
    Aeneas.Std.Mono.slice_index_range_to Aeneas.Std.Mono.slice_copy_from_slice
  have hd : (Aeneas.Std.Mono.ha_default : Result (Array Std.U64 25#usize)) =
      ok (Array.repeat 25#usize 0#u64) := by
    simp [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default]
  simp only [hd, bind_ok]
  apply of_wp
  step*
  simp [LoadedSeed, Array.from_slice, Slice.from_val, w0, w1]

private theorem bv_and_toNat {w : Nat} (x y : BitVec w) :
    (BitVec.and x y).toNat = x.toNat &&& y.toNat :=
  BitVec.toNat_and (x := x) (y := y)

private theorem nat_or_shl_eq_add (x y k : Nat) (hx : x < 2 ^ k) :
    (x ||| (y <<< k)) = x + y * 2 ^ k := by
  induction k generalizing x with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0; simp
  | succ k ih =>
    have hdiv : x / 2 < 2 ^ k := by rw [Nat.pow_succ] at hx; omega
    have h1 := ih (x / 2) hdiv
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      simp [Nat.testBit_zero, Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
    | succ i =>
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      have hsucc : Nat.testBit (x + y * 2 ^ (k + 1)) (i + 1) = Nat.testBit (x / 2 + y * 2 ^ k) i := by
        rw [Nat.testBit_succ, Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by omega)]
      rw [hsucc, ← h1, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_succ]
      simp [Nat.succ_sub_succ]

private theorem fromLEBytes_toNat_eq (l : List (BitVec 8)) :
    (BitVec.fromLEBytes l).toNat = l.foldr (fun b acc => b.toNat + acc * 256) 0 := by
  induction l with
  | nil => simp [BitVec.fromLEBytes]
  | cons b bs ih =>
    simp only [BitVec.fromLEBytes, List.foldr_cons, BitVec.toNat_or, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth, List.length_cons]
    have hlt_b : b.toNat < 2 ^ (8 * (bs.length + 1)) :=
      lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have hlt_bs : (BitVec.fromLEBytes bs).toNat * 256 < 2 ^ (8 * (bs.length + 1)) := by
      have h1 := (BitVec.fromLEBytes bs).isLt
      rw [Nat.mul_add, Nat.pow_add]; norm_num; omega
    have hmod_bs : (BitVec.fromLEBytes bs).toNat < 2 ^ (8 * (bs.length + 1)) := by omega
    rw [Nat.mod_eq_of_lt hlt_b, Nat.mod_eq_of_lt hmod_bs, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by simpa using hlt_bs), ← Nat.shiftLeft_eq,
      nat_or_shl_eq_add b.toNat _ 8 b.isLt, ih]
    rfl

private theorem fromBEBytes_toNat_eq (l : List Std.U8) :
    (BitVec.fromBEBytes (l.map U8.bv)).toNat = toInt (l.map u8ToByte) := by
  unfold BitVec.fromBEBytes toInt
  rw [BitVec.toNat_cast, fromLEBytes_toNat_eq, List.foldr_reverse]
  have hfold : ∀ (xs : List Std.U8) (acc : Nat),
      xs.foldl (fun a b => b.bv.toNat + a * 256) acc =
      (xs.map u8ToByte).foldl (fun a b => 256 * a + b.toNat) acc := by
    intro xs; induction xs with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc; simp only [List.map_cons, List.foldl_cons]
      have hx : (u8ToByte x).toNat = x.bv.toNat := by unfold u8ToByte; rfl
      rw [hx, Nat.add_comm (x.bv.toNat) (acc * 256), Nat.mul_comm 256 acc]
      exact ih _
  simpa [List.foldl_map] using hfold l 0

private theorem u64_from_be_bytes_val (a : Array Std.U8 8#usize) :
    (core.num.U64.from_be_bytes a).val = toInt (a.val.map u8ToByte) := by
  unfold core.num.U64.from_be_bytes
  simpa [UScalar.val] using fromBEBytes_toNat_eq a.val

private theorem u32_from_be_bytes_val (a : Array Std.U8 4#usize) :
    (core.num.U32.from_be_bytes a).val = toInt (a.val.map u8ToByte) := by
  unfold core.num.U32.from_be_bytes
  simpa [UScalar.val] using fromBEBytes_toNat_eq a.val


theorem split_digest_refines_fips (digest : Array Std.U8 30#usize) :
    ∃ md idx_tree idx_leaf,
      slh_dsa.util.split_digest digest = ok (md, idx_tree, idx_leaf) ∧
      bytes md = (bytes digest).take shake_128s.mdBytes ∧
      idx_tree.val = digestTree shake_128s (bytes digest) ∧
      idx_leaf.val = digestLeaf shake_128s (bytes digest) := by
  have h21 : typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE = 21#usize := by
    unfold typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have h63u : typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.USIZE = 63#usize := by
    unfold typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have h63_32 : typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.U32 = 63#u32 := by
    unfold typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.U32; rfl
  have h9u : typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.USIZE = 9#usize := by
    unfold typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have h9_32 : typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.U32 = 9#u32 := by
    unfold typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.U32; rfl
  -- Step 1: md = digest[0..21]
  obtain ⟨s_md, hs_md, hs_md_val⟩ := of_wp
    (e := Aeneas.Std.Mono.array_index_range_to digest { «end» := 21#usize })
    (P := fun s => s.val = digest.val.take 21)
    (by
      unfold Aeneas.Std.Mono.array_index_range_to Aeneas.Std.Mono.slice_index_range_to
      step as ⟨u, hu⟩; simp [hu, List.slice, Array.to_slice, Slice.from_val])
  have hmd_len : s_md.val.length = (21#usize).val := by rw [hs_md_val, List.length_take, digest.property]; decide
  set md : Array Std.U8 21#usize := Array.from s_md.val hmd_len
  have hfrom_md : hybrid_array.Array_2U8UInt_9UInt_10UInt_11UInt_3UInt_4UTermB1B0B1B0B1.from_slice s_md = ok md := by
    unfold hybrid_array.Array_2U8UInt_9UInt_10UInt_11UInt_3UInt_4UTermB1B0B1B0B1.from_slice
    rw [dite_eq_left hmd_len]
  -- Arithmetic constants
  have hsub54 : (63#usize - 9#usize : Result Usize) = ok 54#usize := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := 63#usize - 9#usize) (P := fun u => u.val = 54) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  have hdc7 : core.num.Usize.div_ceil 54#usize 8#usize = ok 7#usize := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := core.num.Usize.div_ceil 54#usize 8#usize) (P := fun u => u.val = 7) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  have hdc2 : core.num.Usize.div_ceil 9#usize 8#usize = ok 2#usize := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := core.num.Usize.div_ceil 9#usize 8#usize) (P := fun u => u.val = 2) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  have hsub1 : (8#usize - 7#usize : Result Usize) = ok 1#usize := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := 8#usize - 7#usize) (P := fun u => u.val = 1) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  have hadd28 : (21#usize + 7#usize : Result Usize) = ok 28#usize := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := 21#usize + 7#usize) (P := fun u => u.val = 28) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  have hsub2 : (4#usize - 2#usize : Result Usize) = ok 2#usize := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := 4#usize - 2#usize) (P := fun u => u.val = 2) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  have hadd30 : (28#usize + 2#usize : Result Usize) = ok 30#usize := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := 28#usize + 2#usize) (P := fun u => u.val = 30) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  have hsub54_32 : (63#u32 - 9#u32 : Result U32) = ok 54#u32 := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := 63#u32 - 9#u32) (P := fun u => u.val = 54) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  -- Step 2: idx_tree_bytes[1..8] := digest[21..28]
  set tree0 : Array Std.U8 8#usize := Array.repeat 8#usize 0#u8
  obtain ⟨⟨s1, back1⟩, hs1, hs1_len, hback1⟩ := of_wp
    (e := Aeneas.Std.Mono.array_index_mut_range_from tree0 { start := 1#usize })
    (P := fun q => q.1.val.length = 7 ∧ ∀ x : Slice Std.U8, x.val.length = 7 → (q.2 x).val = 0#u8 :: x.val)
    (by
      unfold Aeneas.Std.Mono.array_index_mut_range_from Aeneas.Std.Mono.slice_index_mut_range_from Array.to_slice_mut
      step as ⟨sub, wb, hsub, hsub_len, hwb⟩
      refine ⟨by simpa using hsub_len, fun x hx => ?_⟩
      have hw := hwb x
      have hlen8 : (wb x).val.length = (8#usize).val := by
        rw [hw]; simp [List.length_setSlice!, tree0, Array.to_slice, Slice.from_val, Array.repeat, Array.from_val]
      unfold Array.from_slice; rw [dite_eq_left hlen8]
      simp [Array.from_val, hw, List.setSlice!, tree0, Array.to_slice, Slice.from_val, Array.repeat, hx])
  obtain ⟨s2, hs2, hs2_val⟩ := of_wp
    (e := Aeneas.Std.Mono.array_index_range digest { start := 21#usize, «end» := 28#usize })
    (P := fun s => s.val = (digest.val.drop 21).take 7)
    (by
      unfold Aeneas.Std.Mono.array_index_range Aeneas.Std.Mono.slice_index_range
      step as ⟨u, hu⟩; simp [hu, List.slice, Array.to_slice, Slice.from_val])
  obtain ⟨s3, hs3, hs3_val⟩ := of_wp
    (e := Aeneas.Std.Mono.slice_copy_from_slice s1 s2)
    (P := fun s => s.val = (digest.val.drop 21).take 7)
    (by
      unfold Aeneas.Std.Mono.slice_copy_from_slice
      have hs2_len : s2.length = 7 := by simp [Slice.length, hs2_val, digest.property]
      have hs1_l : s1.length = 7 := by simp [Slice.length, hs1_len]
      step as ⟨u, hu⟩; simp [hu, hs2_val])
  -- Step 3: idx_leaf_bytes[2..4] := digest[28..30]
  set leaf0 : Array Std.U8 4#usize := Array.repeat 4#usize 0#u8
  obtain ⟨⟨s4, back2⟩, hs4, hs4_len, hback2⟩ := of_wp
    (e := Aeneas.Std.Mono.array_index_mut_range_from leaf0 { start := 2#usize })
    (P := fun q => q.1.val.length = 2 ∧ ∀ x : Slice Std.U8, x.val.length = 2 → (q.2 x).val = 0#u8 :: 0#u8 :: x.val)
    (by
      unfold Aeneas.Std.Mono.array_index_mut_range_from Aeneas.Std.Mono.slice_index_mut_range_from Array.to_slice_mut
      step as ⟨sub, wb, hsub, hsub_len, hwb⟩
      refine ⟨by simpa using hsub_len, fun x hx => ?_⟩
      have hw := hwb x
      have hlen4 : (wb x).val.length = (4#usize).val := by
        rw [hw]; simp [List.length_setSlice!, leaf0, Array.to_slice, Slice.from_val, Array.repeat, Array.from_val]
      unfold Array.from_slice; rw [dite_eq_left hlen4]
      simp [Array.from_val, hw, List.setSlice!, leaf0, Array.to_slice, Slice.from_val, Array.repeat, hx])
  obtain ⟨s5, hs5, hs5_val⟩ := of_wp
    (e := Aeneas.Std.Mono.array_index_range digest { start := 28#usize, «end» := 30#usize })
    (P := fun s => s.val = (digest.val.drop 28).take 2)
    (by
      unfold Aeneas.Std.Mono.array_index_range Aeneas.Std.Mono.slice_index_range
      step as ⟨u, hu⟩; simp [hu, List.slice, Array.to_slice, Slice.from_val])
  obtain ⟨s6, hs6, hs6_val⟩ := of_wp
    (e := Aeneas.Std.Mono.slice_copy_from_slice s4 s5)
    (P := fun s => s.val = (digest.val.drop 28).take 2)
    (by
      unfold Aeneas.Std.Mono.slice_copy_from_slice
      have hs5_len : s5.length = 2 := by simp [Slice.length, hs5_val, digest.property]
      have hs4_l : s4.length = 2 := by simp [Slice.length, hs4_len]
      step as ⟨u, hu⟩; simp [hu, hs5_val])
  -- Masks
  have hshl54 : core.num.U64.checked_shl 1#u64 54#u32 = some (18014398509481984#u64) := by decide
  have hmask : core.num.U64.wrapping_sub (core.option.Option.unwrap_or (some 18014398509481984#u64) 0#u64) 1#u64 =
      18014398509481983#u64 := by decide
  have hshl9 : (1#u32 <<< 9#usize : Result U32) = ok 512#u32 := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := 1#u32 <<< 9#usize) (P := fun u => u.val = 512)
      (by step as ⟨u, hu, _⟩; rw [hu]; simp [U32.size, U32.numBits])
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  have hmask9 : (512#u32 - 1#u32 : Result U32) = ok 511#u32 := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := 512#u32 - 1#u32) (P := fun u => u.val = 511) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  set idx_tree_bytes1 := back1 s3
  set idx_leaf_bytes1 := back2 s6
  set idx_tree : U64 := core.num.U64.from_be_bytes idx_tree_bytes1 &&& 18014398509481983#u64
  set idx_leaf : U32 := core.num.U32.from_be_bytes idx_leaf_bytes1 &&& 511#u32
  refine ⟨md, idx_tree, idx_leaf, ?_, ?_, ?_, ?_⟩
  · unfold slh_dsa.util.split_digest
    rw [h21, h63u, h63_32, h9u, h9_32]
    rw [hs_md, bind_ok, hfrom_md, bind_ok, hsub54, bind_ok, hdc7, bind_ok, hdc2, bind_ok]
    rw [hsub1, bind_ok, hs1, bind_ok_pair, hadd28, bind_ok, hs2, bind_ok, hs3, bind_ok]
    rw [hsub2, bind_ok, hs4, bind_ok_pair, hadd30, bind_ok, hs5, bind_ok, hs6, bind_ok]
    rw [hsub54_32, bind_ok, hshl54]
    unfold lift; rw [bind_ok, bind_ok, hmask, bind_ok, bind_ok, bind_ok, bind_ok]
    rw [hshl9, bind_ok, hmask9, bind_ok, bind_ok]
  · change bytes md = (bytes digest).take 21
    simp [md, bytes, Array.from_val, hs_md_val, List.map_take]
  · have hs3_len : s3.val.length = 7 := by rw [hs3_val, List.length_take, List.length_drop, digest.property]; decide
    have htb : idx_tree_bytes1.val = 0#u8 :: (digest.val.drop 21).take 7 := by
      rw [hback1 s3 hs3_len, hs3_val]
    have hbe := u64_from_be_bytes_val idx_tree_bytes1
    rw [htb, List.map_cons] at hbe
    have htoInt0 : toInt (u8ToByte 0#u8 :: List.map u8ToByte ((digest.val.drop 21).take 7)) =
        toInt (List.map u8ToByte ((digest.val.drop 21).take 7)) := by
      unfold toInt; simp [u8ToByte]
    rw [htoInt0] at hbe
    have hand : idx_tree.val = (core.num.U64.from_be_bytes idx_tree_bytes1).val % 2 ^ 54 := by
      change (BitVec.and (core.num.U64.from_be_bytes idx_tree_bytes1).bv (18014398509481983#u64).bv).toNat = _
      rw [bv_and_toNat, show (18014398509481983#u64).bv.toNat = 2 ^ 54 - 1 from by decide]
      exact Nat.and_two_pow_sub_one_eq_mod _ 54
    rw [hand, hbe]
    change _ = toInt (((bytes digest).drop 21).take 7) % 2 ^ 54
    simp only [bytes, List.map_take, List.map_drop]
  · have hs6_len : s6.val.length = 2 := by rw [hs6_val, List.length_take, List.length_drop, digest.property]; decide
    have hlb : idx_leaf_bytes1.val = 0#u8 :: 0#u8 :: (digest.val.drop 28).take 2 := by
      rw [hback2 s6 hs6_len, hs6_val]
    have hbe := u32_from_be_bytes_val idx_leaf_bytes1
    rw [hlb, List.map_cons, List.map_cons] at hbe
    have htoInt0 : toInt (u8ToByte 0#u8 :: u8ToByte 0#u8 :: List.map u8ToByte ((digest.val.drop 28).take 2)) =
        toInt (List.map u8ToByte ((digest.val.drop 28).take 2)) := by
      unfold toInt; simp [u8ToByte]
    rw [htoInt0] at hbe
    have hand : idx_leaf.val = (core.num.U32.from_be_bytes idx_leaf_bytes1).val % 2 ^ 9 := by
      change (BitVec.and (core.num.U32.from_be_bytes idx_leaf_bytes1).bv (511#u32).bv).toNat = _
      rw [bv_and_toNat, show (511#u32).bv.toNat = 2 ^ 9 - 1 from by decide]
      exact Nat.and_two_pow_sub_one_eq_mod _ 9
    rw [hand, hbe]
    change _ = toInt (((bytes digest).drop 28).take 2) % 2 ^ 9
    simp only [bytes, List.map_take, List.map_drop]

end SlhDsaGateB
