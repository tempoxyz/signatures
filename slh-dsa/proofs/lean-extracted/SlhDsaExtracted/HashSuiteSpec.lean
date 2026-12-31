import SlhDsaExtracted.ShakeSpec
import HashSig.SLHDSA.Concrete.FIPS

set_option maxHeartbeats 800000
set_option linter.internalConstructors false

namespace SlhDsaExtracted.HashSuiteSpec

open Aeneas Aeneas.Std Result ControlFlow
open slh_dsa_extract_harness
open SlhDsaExtracted.DecodeSpec
open SlhDsaExtracted.ShakeSpec
open SLHDSA SLHDSA.Concrete

/-! ## Local helpers -/

private theorem of_wp {α : Type _} {e : Result α} {P : α → Prop}
    (h : Aeneas.Std.WP.spec e P) : ∃ x, e = ok x ∧ P x := by
  cases e with
  | ret x => exact ⟨x, rfl, (Aeneas.Std.WP.spec_ok x).mp h⟩
  | vis ev k => exact False.elim ((Aeneas.Std.WP.spec_vis ev k).mp h)
  | div => exact False.elim (Aeneas.Std.WP.spec_div.mp h)

private theorem bind_ok_pair {α β γ : Type _} (x : α) (y : β) (f : α → β → Result γ) :
    (do let (a, b) ← (ok (x, y) : Result (α × β)); f a b) = f x y := by
  rw [bind_ok]; rfl

private theorem bind_ok_some_pair {α β γ : Type _} (x : α) (y : β) (g : Result γ) (f : α → β → Result γ) :
    (do let o ← (ok (some (x, y)) : Result (Option (α × β)))
        match o with | none => g | some p => let (a, b) := p; f a b) = f x y := by
  rw [bind_ok]; rfl

private theorem slice_ext_val {α : Type _} {s t : Slice α} (h : s.val = t.val) : s = t := by
  apply Slice.ext_getElem
  · have := congrArg List.length h; simpa using this
  · intro i hi1 hi2
    have := congrArg (fun l => l[i]?) h
    rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at this
    exact Option.some.inj this

private theorem split_first_nil {α : Type _} (s : Slice α) (h : s.val = []) :
    core.slice.Slice.split_first s = ok none := by
  unfold core.slice.Slice.split_first
  split <;> simp_all

private theorem split_first_cons {α : Type _} (s : Slice α) (x : α) (xs : List α)
    (h : s.val = x :: xs) (hb : xs.length ≤ Usize.max) :
    core.slice.Slice.split_first s = ok (some (x, Slice.from xs hb)) := by
  unfold core.slice.Slice.split_first
  split
  · simp_all
  · rename_i x' xs' heq
    rw [h] at heq
    obtain ⟨rfl, rfl⟩ := List.cons.inj heq
    congr 2

private theorem bind_step {α β : Type _} {m : Result α} {a : α} {f : α → Result β} {r : Result β}
    (h1 : m = ok a) (h2 : f a = r) : (m >>= f) = r := by
  rw [h1, bind_tc_ok, h2]

private theorem loop_step_done {α β : Type _} {f : α → Result (ControlFlow α β)} {a : α} {b : β}
    (h : f a = ok (done b)) : loop f a = ok b := by
  rw [loop.eq_1, h, bind_ok]

private theorem loop_step_cont {α β : Type _} {f : α → Result (ControlFlow α β)} {a a' : α} {b : β}
    (h : f a = ok (cont a')) (h2 : loop f a' = ok b) : loop f a = ok b := by
  rw [loop.eq_1, h, bind_ok]; exact h2

private theorem range_next_usize_lt (a b : Usize) (h : a.val < b.val) :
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

private theorem range_next_usize_ge (a b : Usize) (h : b.val ≤ a.val) :
    Aeneas.Std.Mono.range_next_usize { start := a, «end» := b } =
      ok (none, { start := a, «end» := b }) := by
  unfold Aeneas.Std.Mono.range_next_usize
  rw [ite_eq_right (show ¬ (a < b) by change ¬ (a.val < b.val); omega)]

theorem u8ToVcvio_eq_u8ToByte (x : Std.U8) : u8ToVcvio x = u8ToByte x := by
  unfold u8ToVcvio u8ToByte
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  simp

theorem listU8ToByteArray_eq_bytesToByteArray {N : Usize} (a : Array Std.U8 N) :
    listU8ToByteArray a.val = bytesToByteArray (arrayToBytes a) := by
  apply ByteArray.ext; apply _root_.Array.ext
  · simp [listU8ToByteArray, bytesToByteArray, arrayToBytes]
  · intro i h1 h2
    simp only [listU8ToByteArray, bytesToByteArray, arrayToBytes, Vector.toArray_mk,
      List.getElem_toArray, List.getElem_map]
    exact u8ToVcvio_eq_u8ToByte _

theorem byteArrayPrefixOrZero_eq {n : ℕ} (ba : ByteArray) (hsz : ba.size = n) :
    bytesToByteArray (byteArrayPrefixOrZero ba n) = ba := by
  unfold byteArrayPrefixOrZero byteArrayPrefixChecked decodeExact
  have hex : (ba.extract 0 n).toList.length = n := by
    rw [ByteArray.length_toList, ByteArray.size_extract]; omega
  rw [dite_eq_left hex]; dsimp only
  have hbytes : bytesToByteArray (Vector.mk (ba.extract 0 n).toList.toArray hex) = ba.extract 0 n := by
    unfold bytesToByteArray
    have hba_toList : ∀ (b : ByteArray), ByteArray.mk b.toList.toArray = b := by
      intro b
      have h1 : ∀ (i : Nat) (acc : List UInt8),
          ByteArray.toList.loop b i acc = acc.reverse ++ (b.data.toList.drop i) := by
        intro i acc
        fun_induction ByteArray.toList.loop b i acc with
        | case1 i acc h ih =>
          have : i < b.data.size := h
          rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append]
          congr 1
          rw [show b.get! i = b.data.toList[i]'(by rw [_root_.Array.length_toList]; exact this) from by
            simp [ByteArray.get!, _root_.Array.getElem!_eq_getD]; rw [_root_.Array.getElem?_eq_getElem this]; rfl]
          exact (List.drop_eq_getElem_cons (by rw [_root_.Array.length_toList]; exact this)).symm
        | case2 i acc h =>
          have : b.data.size ≤ i := Nat.le_of_not_lt h
          rw [List.drop_eq_nil_of_le (by simpa [_root_.Array.length_toList] using this), List.append_nil]
      have h2 : b.toList = b.data.toList := by unfold ByteArray.toList; rw [h1]; simp
      cases b; simp [h2]
    simpa using hba_toList (ba.extract 0 n)
  rw [hbytes]
  apply ByteArray.ext; apply _root_.Array.ext
  · have hse : (ba.extract 0 n).size = n := by rw [ByteArray.size_extract]; omega
    change (ba.extract 0 n).size = ba.size; omega
  · intro i h1 h2
    have hi : i < (ba.extract 0 n).size := h1
    have hge := ByteArray.getElem_extract hi
    simp at hge ⊢

theorem arrayToBytes_eq_byteArrayPrefixOrZero {N : Usize} (a : Array Std.U8 N) (ba : ByteArray)
    (hba : listU8ToByteArray a.val = ba) :
    arrayToBytes a = byteArrayPrefixOrZero ba N.val := by
  have hsz : ba.size = N.val := by
    rw [← hba]; simp [listU8ToByteArray, ByteArray.size, a.property]
  have h1 := byteArrayPrefixOrZero_eq ba hsz
  have h2 := listU8ToByteArray_eq_bytesToByteArray a
  rw [hba, ← h1] at h2
  apply Vector.ext; intro i hi
  have hv := congrArg (fun b : ByteArray => b.data[i]?) h2
  have hlen1 : i < (bytesToByteArray (arrayToBytes a)).data.size := by simp [bytesToByteArray, hi]
  have hlen2 : i < (bytesToByteArray (byteArrayPrefixOrZero ba N.val)).data.size := by simp [bytesToByteArray, hi]
  rw [_root_.Array.getElem?_eq_getElem hlen1, _root_.Array.getElem?_eq_getElem hlen2] at hv
  simpa [bytesToByteArray] using (Option.some.inj hv).symm

/-! ## Little-endian 8-byte U64 load / store roundtrip -/

def u64FromLe8 (bs : List Std.U8) (off : Nat) (h : off + 8 ≤ bs.length) : Std.U64 :=
  core.num.U64.from_le_bytes (Array.make 8#usize [
    bs[off]'(by omega), bs[off + 1]'(by omega), bs[off + 2]'(by omega), bs[off + 3]'(by omega),
    bs[off + 4]'(by omega), bs[off + 5]'(by omega), bs[off + 6]'(by omega), bs[off + 7]'(by omega)
  ])

theorem to_le_bytes_from_le_bytes (a : Array Std.U8 8#usize) :
    (core.num.U64.to_le_bytes (core.num.U64.from_le_bytes a)).val = a.val := by
  unfold core.num.U64.to_le_bytes core.num.U64.from_le_bytes
  simp only [Array.from_val]
  have hrt : (BitVec.fromLEBytes (List.map U8.bv a.val)).toLEBytes = List.map U8.bv a.val := by
    apply List.ext_getElem
    · simp [BitVec.toLEBytes_length, a.property]
    · intro i hi1 hi2
      apply BitVec.eq_of_getElem_eq; intro j hj
      have hlen : (List.map U8.bv a.val).length = 8 := by simp [a.property]
      have hi8 : i < 8 := by simpa [hlen] using hi2
      have h1 := BitVec.getElem!_toLEBytes (BitVec.fromLEBytes (List.map U8.bv a.val)) i j hj
      have h2 := BitVec.fromLEBytes_getElem! (List.map U8.bv a.val) (8 * i + j)
      have hdiv : (8 * i + j) / 8 = i := by omega
      have hmod : (8 * i + j) % 8 = j := by omega
      rw [hdiv, hmod] at h2
      rw [List.Inhabited_getElem_eq_getElem! _ _ hi1, List.Inhabited_getElem_eq_getElem! _ _ hi2]
      rw [← BitVec.getElem!_eq_getElem _ _ hj, ← BitVec.getElem!_eq_getElem _ _ hj, h1, h2]
      simp [Byte.testBit, BitVec.getElem!_eq_testBit_toNat]
  have hcast : ∀ {n m : Nat} (h : n = m) (x : BitVec n), (x.cast h).toLEBytes = x.toLEBytes := by
    intro n m h x; subst h; rfl
  rw [hcast, hrt, List.map_map]
  conv_rhs => rw [← List.map_id a.val]
  apply List.map_congr_left; intro x _; cases x; rfl

def ShakeSuiteInv (pk_seed : Array Std.U8 16#usize) (ht : slh_dsa.hashes.shake.Shake) : Prop :=
  ht.pk_seed.val = [
    u64FromLe8 pk_seed.val 0 (by rw [pk_seed.property]; decide),
    u64FromLe8 pk_seed.val 8 (by rw [pk_seed.property]; decide),
    0#u64, 0#u64
  ]

theorem new_from_pk_seed_spec (pk_seed : Array Std.U8 16#usize) :
    ∃ ht : slh_dsa.hashes.shake.Shake,
      slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.new_from_pk_seed pk_seed = ok ht ∧
      ShakeSuiteInv pk_seed ht := by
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
  rw [hload, bind_ok]; dsimp only; rw [bind_ok]
  refine ⟨_, rfl, ?_⟩
  unfold ShakeSuiteInv Array.from_slice
  rw [dite_eq_left (by simp [Slice.from_val])]
  simp [Array.from_val, Slice.from_val]; exact ⟨rfl, rfl⟩

/-- Inner byte-copy loop of store: copies le[0..8] into s at offset o. -/
private theorem store_inner_copy
    (le : Array U8 8#usize) (s : Slice U8) (o : Usize)
    (hlen : o.val + 8 ≤ s.val.length)
    (hmax : s.val.length ≤ UScalar.cMax UScalarTy.Usize)
    (hbnd : o.val + 7 < UScalar.cMax UScalarTy.Usize) :
    ∃ result : Slice U8,
      slh_dsa.hashes.shake.store_loop0_loop0
        { start := 0#usize, «end» := 8#usize } s le o = ok result ∧
      result.val.length = s.val.length ∧
      result.val = s.val.take o.val ++ le.val ++ s.val.drop (o.val + 8) := by
  -- Generalized loop via getElem? invariant (avoids proof obligations inside ∀ type)
  suffices gen : ∀ (k : Nat) (j : Usize) (bytes : Slice U8),
      j.val + k = 8 →
      bytes.val.length = s.val.length →
      (∀ n, bytes.val[n]? =
        if o.val ≤ n ∧ n < o.val + j.val then le.val[n - o.val]? else s.val[n]?) →
      ∃ result : Slice U8,
        slh_dsa.hashes.shake.store_loop0_loop0
          { start := j, «end» := 8#usize } bytes le o = ok result ∧
        result.val.length = s.val.length ∧
        (∀ n, result.val[n]? =
          if o.val ≤ n ∧ n < o.val + 8 then le.val[n - o.val]? else s.val[n]?) by
    obtain ⟨result, hrun, hlen_r, hspec⟩ := gen 8 0#usize s (by simp) rfl (by intro n; simp)
    refine ⟨result, hrun, hlen_r, ?_⟩
    apply List.ext_getElem?; intro n; rw [hspec n]; symm
    -- Goal: ((s.take o ++ le) ++ s.drop(o+8))[n]? = if ... then le[n-o]? else s[n]?
    have ho_le : o.val ≤ s.val.length := by omega
    have hle_len : le.val.length = 8 := by rw [le.property]; simp
    rw [List.getElem?_append]
    simp only [List.length_append, List.length_take, Nat.min_eq_left ho_le, hle_len]
    split
    · -- n < o + 8
      rename_i hn
      rw [List.getElem?_append]
      simp only [List.length_take, Nat.min_eq_left ho_le]
      split
      · -- n < o
        rename_i hno
        rw [List.getElem?_take, if_pos hno]
        rw [if_neg (by push_neg; intro h; omega)]
      · -- o ≤ n
        rename_i hno; push_neg at hno
        rw [if_pos ⟨hno, hn⟩]
    · -- n ≥ o + 8
      rename_i hn; push_neg at hn
      rw [List.getElem?_drop, show o.val + 8 + (n - (o.val + 8)) = n from by omega]
      rw [if_neg (by push_neg; intro _; omega)]
  -- Main induction
  intro k; induction k with
  | zero =>
    intro j bytes hj hlen_b hinv
    have hj8 : j.val = 8 := by omega
    refine ⟨bytes, ?_, hlen_b, ?_⟩
    · unfold slh_dsa.hashes.shake.store_loop0_loop0
      apply loop_step_done
      unfold slh_dsa.hashes.shake.store_loop0_loop0.body; dsimp only
      rw [range_next_usize_ge j 8#usize (by simp; omega), bind_ok_pair]
    · intro n; rw [hinv n, hj8]
  | succ k ih =>
    intro j bytes hj hlen_b hinv
    have hj_lt : j.val < 8 := by omega
    set le_j : U8 := le.val[j.val]'(by rw [le.property]; simp; omega)
    -- Build o+j as explicit BitVec Usize
    set oj : Usize := ⟨BitVec.ofNat System.Platform.numBits (o.val + j.val)⟩
    have hoj_val : oj.val = o.val + j.val := by
      show (BitVec.ofNat System.Platform.numBits (o.val + j.val)).toNat = o.val + j.val
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by scalar_tac)]
    set bytes1 : Slice U8 := Slice.set bytes oj le_j
    have hlen_b1 : bytes1.val.length = s.val.length := by
      simp [bytes1, Slice.set_val_eq, hlen_b]
    have hoj_lt_len : oj.val < bytes.val.length := by rw [hlen_b, hoj_val]; omega
    -- Invariant at j+1 using getElem?
    have hinv1 : ∀ n, bytes1.val[n]? =
        if o.val ≤ n ∧ n < o.val + (j.val + 1) then le.val[n - o.val]? else s.val[n]? := by
      intro n
      simp only [bytes1, Slice.set_val_eq, Slice.setAtNat, List.getElem?_set]
      by_cases heq : oj.val = n
      · -- n = o + j: element was set to le_j
        subst heq
        rw [if_pos rfl, if_pos hoj_lt_len]
        rw [if_pos (show o.val ≤ oj.val ∧ oj.val < o.val + (j.val + 1) from by
          rw [hoj_val]; exact ⟨Nat.le_add_right .., by omega⟩)]
        show some le_j = le.val[oj.val - o.val]?
        rw [show oj.val - o.val = j.val from by rw [hoj_val]; omega]
        exact (getElem?_pos le.val j.val (by rw [le.property]; simp; omega)).symm
      · -- n ≠ o + j: unchanged
        rw [if_neg heq, hinv n]
        apply if_congr _ rfl rfl
        constructor
        · exact fun ⟨h1, h2⟩ => ⟨h1, by omega⟩
        · intro ⟨h1, h2⟩; exact ⟨h1, by rw [hoj_val] at heq; omega⟩
    -- Build j+1 as Usize
    set j1 : Usize := ⟨BitVec.ofNat System.Platform.numBits (j.val + 1)⟩
    have hj1_val : j1.val = j.val + 1 := by
      show (BitVec.ofNat System.Platform.numBits (j.val + 1)).toNat = j.val + 1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by scalar_tac)]
    -- Convert hinv1 to use j1
    have hinv1' : ∀ n, bytes1.val[n]? =
        if o.val ≤ n ∧ n < o.val + j1.val then le.val[n - o.val]? else s.val[n]? := by
      intro n; rw [hinv1 n, hj1_val]
    -- Apply IH
    obtain ⟨result, hrun, hlen_r, hresult⟩ := ih j1 bytes1 (by rw [hj1_val]; omega) hlen_b1 hinv1'
    refine ⟨result, ?_, hlen_r, hresult⟩
    -- Show loop body steps from (j, bytes) to (j1, bytes1)
    unfold slh_dsa.hashes.shake.store_loop0_loop0
    apply loop_step_cont (a' := ({ start := j1, «end» := 8#usize }, bytes1))
    · unfold slh_dsa.hashes.shake.store_loop0_loop0.body; dsimp only
      rw [range_next_usize_lt j 8#usize (by simp; omega), bind_ok_pair]; dsimp only
      have hle_read : Array.index_usize le j = ok le_j := by
        unfold Array.index_usize; simp [le.property, hj_lt, le_j]
      rw [hle_read, bind_ok]
      have hoj_add : (o + j : Result Usize) = ok oj := by
        show UScalar.add o j = ok oj
        unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt ofOption UScalar.check_bounds
        rw [dite_eq_left (show decide (o.val + j.val < 2 ^ UScalarTy.Usize.numBits) = true from by
          simp only [decide_eq_true_eq]; scalar_tac)]
        dsimp only; congr 1; exact UScalar.eq_of_val_eq (by
          show o.val + j.val = (⟨BitVec.ofNat System.Platform.numBits (o.val + j.val)⟩ : Usize).val
          exact hoj_val.symm)
      rw [hoj_add, bind_ok]
      have hmut : Slice.index_mut_usize bytes oj =
          ok (bytes.val[oj.val]'(by omega), Slice.set bytes oj) := by
        unfold Slice.index_mut_usize Slice.index_usize
        simp [show oj.val < bytes.val.length from hoj_lt_len]
      rw [hmut, bind_ok_pair]
    · exact hrun

theorem store_pk_seed_bind {α : Type} (pk_seed : Array Std.U8 16#usize)
    (ht : slh_dsa.hashes.shake.Shake) (hinv : ShakeSuiteInv pk_seed ht)
    (f : Slice Std.U8 → Result α) :
    (do
      let s ← Aeneas.Std.Mono.array_index_range_to ht.pk_seed { «end» := 2#usize }
      let (s1, back) ← Aeneas.Std.Mono.array_index_mut_range_to (Array.repeat 32#usize 0#u8) { «end» := 16#usize }
      let s2 ← slh_dsa.hashes.shake.store s s1
      let s3 ← Aeneas.Std.Mono.array_index_range_to (back s2) { «end» := 16#usize }
      f s3) = f (Array.to_slice pk_seed) := by
  set seed_bytes : Array Std.U8 32#usize := Array.repeat 32#usize 0#u8
  have hdiv : (16#usize / 8#usize : Result Usize) = ok 2#usize := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := 16#usize / 8#usize) (P := fun u => u.val = 2) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  set w0 := u64FromLe8 pk_seed.val 0 (by rw [pk_seed.property]; decide)
  set w1 := u64FromLe8 pk_seed.val 8 (by rw [pk_seed.property]; decide)
  have hs : Aeneas.Std.Mono.array_index_range_to ht.pk_seed { «end» := 2#usize } =
      ok (Slice.from [w0, w1] (by scalar_tac)) := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := Aeneas.Std.Mono.array_index_range_to ht.pk_seed { «end» := 2#usize })
      (P := fun u => u.val = [w0, w1])
      (by
        unfold Aeneas.Std.Mono.array_index_range_to Aeneas.Std.Mono.slice_index_range_to
        step as ⟨u, hu⟩; simp only [hu, List.slice, Array.to_slice, Slice.from_val, List.drop_zero]; rw [show 2 - 0 = 2 from rfl, show ht.pk_seed.val = [w0, w1, 0#u64, 0#u64] from hinv]; rfl)
    rw [hu]; congr 1; apply slice_ext_val; simp [Slice.from_val, huv]
  rw [hs, bind_ok]
  obtain ⟨⟨s1, back⟩, hs1, hs1_val, hback⟩ := of_wp
    (e := Aeneas.Std.Mono.array_index_mut_range_to seed_bytes { «end» := 16#usize })
    (P := fun q => q.1.val = List.replicate 16 0#u8 ∧ ∀ x : Slice Std.U8, x.val.length = 16 → (q.2 x).val.take 16 = x.val)
    (by
      unfold Aeneas.Std.Mono.array_index_mut_range_to Aeneas.Std.Mono.slice_index_mut_range_to Array.to_slice_mut
      step as ⟨sub, back, hsub, hsub_len, hback⟩
      refine ⟨?_, ?_⟩
      · simpa [seed_bytes, Array.to_slice, Slice.from_val, Array.repeat, Array.from_val, List.slice] using hsub
      · intro x hx_len; have hx := hback x
        have hlen32 : (back x).val.length = (32#usize).val := by
          rw [hx]; simp [List.length_setSlice!, seed_bytes, Array.to_slice, Slice.from_val, Array.repeat, Array.from_val]
        unfold Array.from_slice
        rw [dite_eq_left hlen32]
        have hsb_len : (seed_bytes.to_slice).val.length = 32 := by
          simp [seed_bytes, Array.to_slice, Slice.from_val, Array.repeat, Array.from_val]
        simp only [Array.from_val, hx, List.setSlice!, List.take_zero, List.nil_append,
          hx_len, hsb_len, Nat.sub_zero, Nat.min_eq_left (by decide : 16 ≤ 32)]
        rw [List.take_append_of_le_length (by simp [hx_len]), List.take_of_length_le (by simp [hx_len])]
        exact List.take_of_length_le (by omega))
  rw [hs1, bind_ok_pair]
  have hstore : slh_dsa.hashes.shake.store (Slice.from [w0, w1] (by scalar_tac)) s1 =
      ok (Array.to_slice pk_seed) := by
    unfold slh_dsa.hashes.shake.store
    have hlw : Slice.len (Slice.from [w0, w1] (by scalar_tac)) = 2#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.from_val]
    have hlb : Slice.len s1 = 16#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, hs1_val]
    rw [hlw, hlb]; dsimp only; rw [hdiv, bind_ok]
    have hmin : core.cmp.impls.OrdUsize.min 2#usize 2#usize = 2#usize := by
      unfold core.cmp.impls.OrdUsize.min; simp
    rw [hmin]; unfold lift Aeneas.Std.Mono.range_into_iter; rw [bind_ok, bind_ok]
    set mid : Slice Std.U8 := Slice.from (pk_seed.val.take 8 ++ List.replicate 8 0#u8) (by simp [pk_seed.property]; scalar_tac)
    unfold slh_dsa.hashes.shake.store_loop0
    apply loop_step_cont (a' := ({ start := 1#usize, «end» := 2#usize }, mid))
    · dsimp only; unfold slh_dsa.hashes.shake.store_loop0.body
      rw [range_next_usize_lt 0#usize 2#usize (by decide), bind_ok_pair]; dsimp only
      have hmul0 : (0#usize * 8#usize : Result Usize) = ok 0#usize := by
        obtain ⟨u, hu, huv⟩ := of_wp (e := 0#usize * 8#usize) (P := fun u => u.val = 0) (by step; omega)
        rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
      have hi0 : Slice.index_usize (Slice.from [w0, w1] (by scalar_tac)) 0#usize = ok w0 := by
        obtain ⟨u, hu, heq⟩ := of_wp (e := Slice.index_usize (Slice.from [w0, w1] (by scalar_tac)) 0#usize)
          (P := fun u => u = w0) (by step; simp [Slice.from_val] at *; assumption)
        rw [hu, heq]
      rw [hi0, bind_ok]; unfold lift; rw [bind_ok, hmul0, bind_ok]
      unfold Aeneas.Std.Mono.range_into_iter; rw [bind_ok]
      have hle0 : (core.num.U64.to_le_bytes w0).val = pk_seed.val.take 8 := by
        have h := to_le_bytes_from_le_bytes (Array.make 8#usize [
          pk_seed.val[0]'(by rw [pk_seed.property]; decide), pk_seed.val[1]'(by rw [pk_seed.property]; decide),
          pk_seed.val[2]'(by rw [pk_seed.property]; decide), pk_seed.val[3]'(by rw [pk_seed.property]; decide),
          pk_seed.val[4]'(by rw [pk_seed.property]; decide), pk_seed.val[5]'(by rw [pk_seed.property]; decide),
          pk_seed.val[6]'(by rw [pk_seed.property]; decide), pk_seed.val[7]'(by rw [pk_seed.property]; decide)])
        change (core.num.U64.to_le_bytes (u64FromLe8 pk_seed.val 0 _)).val = _
        unfold u64FromLe8; rw [h]
        apply List.ext_getElem (by simp [pk_seed.property])
        intro j hj1 hj2; have hj8 : j < 8 := by simpa using hj1
        interval_cases j <;> simp [Array.make, Array.from_val]
      obtain ⟨r0, hr0, _, hr0_val⟩ := store_inner_copy
        (core.num.U64.to_le_bytes w0) s1 0#usize
        (by simp [hs1_val]) (by simp [hs1_val]; scalar_tac) (by scalar_tac)
      rw [hr0, bind_ok]
      congr 1; congr 1; apply Prod.ext
      · dsimp only; congr 1; apply UScalar.eq_of_val_eq
        change (BitVec.ofNat System.Platform.numBits (0 + 1)).toNat = 1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with hnb | hnb <;> rw [hnb] <;> decide)]
      · apply slice_ext_val; rw [hr0_val, hle0]; simp [mid, Slice.from_val, hs1_val]
    · apply loop_step_cont (a' := ({ start := 2#usize, «end» := 2#usize }, Array.to_slice pk_seed))
      · dsimp only; unfold slh_dsa.hashes.shake.store_loop0.body
        rw [range_next_usize_lt 1#usize 2#usize (by decide), bind_ok_pair]; dsimp only
        have hmul1 : (1#usize * 8#usize : Result Usize) = ok 8#usize := by
          obtain ⟨u, hu, huv⟩ := of_wp (e := 1#usize * 8#usize) (P := fun u => u.val = 8) (by step; omega)
          rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
        have hi1 : Slice.index_usize (Slice.from [w0, w1] (by scalar_tac)) 1#usize = ok w1 := by
          obtain ⟨u, hu, heq⟩ := of_wp (e := Slice.index_usize (Slice.from [w0, w1] (by scalar_tac)) 1#usize)
            (P := fun u => u = w1) (by step; simp [Slice.from_val] at *; assumption)
          rw [hu, heq]
        rw [hi1, bind_ok]; unfold lift; rw [bind_ok, hmul1, bind_ok]
        unfold Aeneas.Std.Mono.range_into_iter; rw [bind_ok]
        have hle1 : (core.num.U64.to_le_bytes w1).val = pk_seed.val.drop 8 := by
          have h := to_le_bytes_from_le_bytes (Array.make 8#usize [
            pk_seed.val[8]'(by rw [pk_seed.property]; decide), pk_seed.val[9]'(by rw [pk_seed.property]; decide),
            pk_seed.val[10]'(by rw [pk_seed.property]; decide), pk_seed.val[11]'(by rw [pk_seed.property]; decide),
            pk_seed.val[12]'(by rw [pk_seed.property]; decide), pk_seed.val[13]'(by rw [pk_seed.property]; decide),
            pk_seed.val[14]'(by rw [pk_seed.property]; decide), pk_seed.val[15]'(by rw [pk_seed.property]; decide)])
          change (core.num.U64.to_le_bytes (u64FromLe8 pk_seed.val 8 _)).val = _
          unfold u64FromLe8; rw [h]
          apply List.ext_getElem (by simp [pk_seed.property])
          intro j hj1 hj2; have hj8 : j < 8 := by simpa using hj1
          interval_cases j <;> simp [Array.make, Array.from_val]
        obtain ⟨r1, hr1, _, hr1_val⟩ := store_inner_copy
          (core.num.U64.to_le_bytes w1) mid 8#usize
          (by simp [mid, Slice.from_val, pk_seed.property])
          (by simp [mid, Slice.from_val, pk_seed.property]; scalar_tac)
          (by scalar_tac)
        rw [hr1, bind_ok]
        congr 1; congr 1; apply Prod.ext
        · dsimp only; congr 1; apply UScalar.eq_of_val_eq
          change (BitVec.ofNat System.Platform.numBits (1 + 1)).toNat = 2
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with hnb | hnb <;> rw [hnb] <;> decide)]
        · apply slice_ext_val; rw [hr1_val, hle1]
          simp [mid, Slice.from_val, Array.to_slice, pk_seed.property]
      · apply loop_step_done; dsimp only; unfold slh_dsa.hashes.shake.store_loop0.body
        rw [range_next_usize_ge 2#usize 2#usize (by decide), bind_ok_pair]
  rw [hstore, bind_ok]
  obtain ⟨u, hu, huv⟩ := of_wp (e := Aeneas.Std.Mono.array_index_range_to (back (Array.to_slice pk_seed)) { «end» := 16#usize })
    (P := fun u => u.val = pk_seed.val)
    (by
      unfold Aeneas.Std.Mono.array_index_range_to Aeneas.Std.Mono.slice_index_range_to
      step as ⟨u, hu⟩
      have hbt := hback (Array.to_slice pk_seed) (by simp [Array.to_slice, Slice.from_val, pk_seed.property])
      simp only [Array.to_slice, Slice.from_val, List.slice, List.drop_zero] at hbt hu ⊢
      rw [hu, show 16 - 0 = 16 from rfl, hbt])
  have hueq : u = Array.to_slice pk_seed := slice_ext_val (by simp [Array.to_slice, Slice.from_val, huv])
  rw [hu, hueq, bind_ok]

/-! ## Message group / parts absorption and H_msg -/

def flattenGroup (g : Slice (Slice Std.U8)) : ByteArray :=
  g.val.foldl (fun acc s => acc ++ listU8ToByteArray s.val) ByteArray.empty

def flattenParts (p : Slice (Slice (Slice Std.U8))) : ByteArray :=
  p.val.foldl (fun acc g => acc ++ flattenGroup g) ByteArray.empty

private theorem foldl_ba_append {α : Type _} (f : α → ByteArray) (l : List α) (init : ByteArray) :
    l.foldl (fun acc x => acc ++ f x) init = init ++ l.foldl (fun acc x => acc ++ f x) ByteArray.empty := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ByteArray.empty_append]
    rw [ih (init ++ f x), ih (f x), ByteArray.append_assoc]

theorem update_msg_group_spec (g : Slice (Slice Std.U8)) :
    ∀ {acc : ByteArray} {s : _root_.slh_dsa_extract_harness.shake.Shake},
      Shake256AbsorbingInv acc s →
      ∃ s', slh_dsa.hashes.shake.h_msg_absorb_parts s g = ok s' ∧
        Shake256AbsorbingInv (acc ++ flattenGroup g) s' := by
  have haux : ∀ (n : Nat) (g : Slice (Slice Std.U8)), g.val.length = n →
      ∀ {acc : ByteArray} {s : _root_.slh_dsa_extract_harness.shake.Shake},
        Shake256AbsorbingInv acc s →
        ∃ s', slh_dsa.hashes.shake.h_msg_absorb_parts s g = ok s' ∧
          Shake256AbsorbingInv (acc ++ flattenGroup g) s' := by
    intro n; induction n with
    | zero =>
      intro g hlen acc s hinv
      have hnil : g.val = [] := List.eq_nil_of_length_eq_zero hlen
      refine ⟨s, ?_, ?_⟩
      · rw [slh_dsa.hashes.shake.h_msg_absorb_parts.eq_1]
        have hie : core.slice.Slice.is_empty g = ok true := by
          unfold core.slice.Slice.is_empty; simp [Slice.length, hnil]
        rw [hie, bind_ok]; rfl
      · simp [flattenGroup, hnil, hinv]
    | succ n ih =>
      intro g hlen acc s hinv
      rcases List.exists_cons_of_ne_nil (show g.val ≠ [] by intro h; simp [h] at hlen) with ⟨first, rest, hcons⟩
      let restSlice : Slice (Slice Std.U8) := Slice.from rest (by have := g.property; rw [hcons] at this; simp at this; omega)
      have hrest_len : restSlice.val.length = n := by simp [restSlice, Slice.from_val]; simp [hcons] at hlen; exact hlen
      obtain ⟨s1, hs1, hs1_inv⟩ := shake256_update_spec hinv first
      obtain ⟨s2, hs2, hs2_inv⟩ := ih restSlice hrest_len hs1_inv
      refine ⟨s2, ?_, ?_⟩
      · rw [slh_dsa.hashes.shake.h_msg_absorb_parts.eq_1]
        have hie : core.slice.Slice.is_empty g = ok false := by
          unfold core.slice.Slice.is_empty; simp [Slice.length, hcons]
        rw [hie, bind_ok, if_neg (by decide)]
        have hidx : Slice.index_usize g 0#usize = ok first := by
          obtain ⟨u, hu, heq⟩ := of_wp (e := Slice.index_usize g 0#usize)
            (P := fun u => u = first) (by step; simp [Slice.from_val, hcons] at *; assumption)
          rw [hu, heq]
        rw [hidx, bind_ok]
        unfold SharedSliceU8.Insts.CoreConvertAsRefSliceU8.as_ref
        rw [bind_ok, hs1, bind_ok]
        have hrf : Aeneas.Std.Mono.slice_index_range_from g { start := 1#usize } = ok restSlice := by
          obtain ⟨u, hu, huv⟩ := of_wp (e := Aeneas.Std.Mono.slice_index_range_from g { start := 1#usize })
            (P := fun u => u.val = rest)
            (by unfold Aeneas.Std.Mono.slice_index_range_from; step as ⟨u, hu⟩
                simp [hcons, Slice.from_val] at hu ⊢; exact hu)
          rw [hu]; congr 1; apply slice_ext_val; simp [Slice.from_val, huv, restSlice]
        rw [hrf, bind_ok, hs2]
      · have hfg : flattenGroup g = listU8ToByteArray first.val ++ flattenGroup restSlice := by
          unfold flattenGroup; simp only [hcons, List.foldl_cons, ByteArray.empty_append, restSlice, Slice.from_val]
          exact foldl_ba_append (fun s => listU8ToByteArray s.val) rest (listU8ToByteArray first.val)
        rw [hfg, ← ByteArray.append_assoc]; exact hs2_inv
  intro acc s hinv; exact haux g.val.length g rfl hinv

theorem update_msg_parts_spec (p : Slice (Slice (Slice Std.U8))) :
    ∀ {acc : ByteArray} {s : _root_.slh_dsa_extract_harness.shake.Shake},
      Shake256AbsorbingInv acc s →
      ∃ s', slh_dsa.hashes.shake.h_msg_absorb_msg s p = ok s' ∧
        Shake256AbsorbingInv (acc ++ flattenParts p) s' := by
  have haux : ∀ (n : Nat) (p : Slice (Slice (Slice Std.U8))), p.val.length = n →
      ∀ {acc : ByteArray} {s : _root_.slh_dsa_extract_harness.shake.Shake},
        Shake256AbsorbingInv acc s →
        ∃ s', slh_dsa.hashes.shake.h_msg_absorb_msg s p = ok s' ∧
          Shake256AbsorbingInv (acc ++ flattenParts p) s' := by
    intro n; induction n with
    | zero =>
      intro p hlen acc s hinv
      have hnil : p.val = [] := List.eq_nil_of_length_eq_zero hlen
      refine ⟨s, ?_, ?_⟩
      · rw [slh_dsa.hashes.shake.h_msg_absorb_msg.eq_1]
        have hie : core.slice.Slice.is_empty p = ok true := by
          unfold core.slice.Slice.is_empty; simp [Slice.length, hnil]
        rw [hie, bind_ok]; rfl
      · simp [flattenParts, hnil, hinv]
    | succ n ih =>
      intro p hlen acc s hinv
      rcases List.exists_cons_of_ne_nil (show p.val ≠ [] by intro h; simp [h] at hlen) with ⟨first, rest, hcons⟩
      let restSlice : Slice (Slice (Slice Std.U8)) := Slice.from rest (by have := p.property; rw [hcons] at this; simp at this; omega)
      have hrest_len : restSlice.val.length = n := by simp [restSlice, Slice.from_val]; simp [hcons] at hlen; exact hlen
      obtain ⟨s1, hs1, hs1_inv⟩ := update_msg_group_spec first hinv
      obtain ⟨s2, hs2, hs2_inv⟩ := ih restSlice hrest_len hs1_inv
      refine ⟨s2, ?_, ?_⟩
      · rw [slh_dsa.hashes.shake.h_msg_absorb_msg.eq_1]
        have hie : core.slice.Slice.is_empty p = ok false := by
          unfold core.slice.Slice.is_empty; simp [Slice.length, hcons]
        rw [hie, bind_ok, if_neg (by decide)]
        have hidx : Slice.index_usize p 0#usize = ok first := by
          obtain ⟨u, hu, heq⟩ := of_wp (e := Slice.index_usize p 0#usize)
            (P := fun u => u = first) (by step; simp [Slice.from_val, hcons] at *; assumption)
          rw [hu, heq]
        rw [hidx, bind_ok, hs1, bind_ok]
        have hrf : Aeneas.Std.Mono.slice_index_range_from p { start := 1#usize } = ok restSlice := by
          obtain ⟨u, hu, huv⟩ := of_wp (e := Aeneas.Std.Mono.slice_index_range_from p { start := 1#usize })
            (P := fun u => u.val = rest)
            (by unfold Aeneas.Std.Mono.slice_index_range_from; step as ⟨u, hu⟩
                simp [hcons, Slice.from_val] at hu ⊢; exact hu)
          rw [hu]; congr 1; apply slice_ext_val; simp [Slice.from_val, huv, restSlice]
        rw [hrf, bind_ok, hs2]
      · have hfp : flattenParts p = flattenGroup first ++ flattenParts restSlice := by
          unfold flattenParts; simp only [hcons, List.foldl_cons, ByteArray.empty_append, restSlice, Slice.from_val]
          exact foldl_ba_append flattenGroup rest (flattenGroup first)
        rw [hfp, ← ByteArray.append_assoc]; exact hs2_inv
  intro acc s hinv; exact haux p.val.length p rfl hinv

theorem h_msg_refines_vcvio
    (rand : Array Std.U8 16#usize) (pk_seed : slh_dsa.verifying_key.PkSeed)
    (pk_root : Array Std.U8 16#usize) (msg : Slice (Slice (Slice Std.U8))) :
    ∃ out : Array Std.U8 30#usize,
      slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.h_msg rand pk_seed pk_root msg = ok out ∧
      arrayToBytes out =
        shakeHmsg FipsParameterSet.SLHDSA_SHAKE_128s.params
          (arrayToBytes rand) (arrayToBytes pk_seed) (arrayToBytes pk_root) (flattenParts msg).data.toList := by
  obtain ⟨h0, hh0, hh0_inv⟩ := shake256_default_spec
  obtain ⟨h1, hh1, hh1_inv⟩ := shake256_update_spec hh0_inv (Array.to_slice rand)
  obtain ⟨h2, hh2, hh2_inv⟩ := shake256_update_spec hh1_inv (Array.to_slice pk_seed)
  obtain ⟨h3, hh3, hh3_inv⟩ := shake256_update_spec hh2_inv (Array.to_slice pk_root)
  obtain ⟨h4, hh4, hh4_inv⟩ := update_msg_parts_spec msg hh3_inv
  let out0 : Array Std.U8 30#usize := Array.repeat 30#usize 0#u8
  obtain ⟨s4, hs4, hs4_len, hs4_eq⟩ := shake256_finalize_xof_into_spec hh4_inv (Array.to_slice out0)
  have hout_def : (Aeneas.Std.Mono.ha_default : Result (Array Std.U8 30#usize)) = ok out0 := by
    simp [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default, out0]
  refine ⟨out0.from_slice s4, ?_, ?_⟩
  · unfold slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.h_msg
      Aeneas.Std.Mono.ha_as_slice Aeneas.Std.Mono.ha_as_mut_slice Array.to_slice_mut
      slh_dsa.verifying_key.PkSeed.Insts.CoreConvertAsRefSliceU8.as_ref
      ArrayU816.Insts.CoreConvertAsRefSliceU8.as_ref
      digest.Update.chain.default SharedSliceU8.Insts.CoreConvertAsRefSliceU8.as_ref
    rw [hh0, bind_ok, bind_ok, bind_ok, hh1, bind_ok, bind_ok, bind_ok, hh2, bind_ok, bind_ok, hh3, bind_ok,
      hh4, bind_ok, hout_def, bind_ok, bind_ok_pair, hs4, bind_ok]
  · have hfrom : (out0.from_slice s4).val = s4.val := by
      unfold Array.from_slice
      rw [dite_eq_left (by simpa [out0, Array.to_slice, Slice.from_val] using hs4_len)]
      simp [Array.from_val]
    have hba : listU8ToByteArray (out0.from_slice s4).val =
        VCVio.Algorithms.Keccak.shake256
          (bytesToByteArray (arrayToBytes rand) ++ bytesToByteArray (arrayToBytes pk_seed) ++
            bytesToByteArray (arrayToBytes pk_root) ++ ByteArray.mk (flattenParts msg).data.toList.toArray) 30 := by
      rw [hfrom, hs4_eq]
      have hlen30 : (Array.to_slice out0).val.length = 30 := by simp [out0, Array.to_slice, Slice.from_val]
      rw [hlen30]
      congr 1
      have hfl : ByteArray.mk (flattenParts msg).data.toList.toArray = flattenParts msg := by
        cases flattenParts msg; simp
      rw [hfl, ByteArray.empty_append]
      simp only [Array.to_slice, Slice.from_val, listU8ToByteArray_eq_bytesToByteArray]
    exact arrayToBytes_eq_byteArrayPrefixOrZero (out0.from_slice s4) _ hba

/-! ## f, h, h_1, t, t_1 refinement against VCVio shakeF, shakeH, shakeTl -/

private theorem ha_default_u8_16 :
    (Aeneas.Std.Mono.ha_default : Result (Array Std.U8 16#usize)) = ok (Array.repeat 16#usize 0#u8) := by
  simp [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default]

theorem f_refines_vcvio (pk_seed : Array Std.U8 16#usize) (ht : slh_dsa.hashes.shake.Shake)
    (hinv : ShakeSuiteInv pk_seed ht) (adrs : slh_dsa.address.ForsTree)
    (m : Array Std.U8 16#usize) (vAdrs : Adrs)
    (hadrs : ∀ s, zerocopy.IntoBytes.as_bytes_1.default adrs = ok s → listU8ToByteArray s.val = shakeAddress vAdrs) :
    ∃ out : Array Std.U8 16#usize,
      slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.f ht adrs m = ok out ∧
      arrayToBytes out = shakeF (arrayToBytes pk_seed) vAdrs (arrayToBytes m) := by
  obtain ⟨adrsS, hadrsS⟩ : ∃ s, zerocopy.IntoBytes.as_bytes_1.default adrs = ok s := ⟨_, rfl⟩
  have hadrs_ba := hadrs adrsS hadrsS
  obtain ⟨h0, hh0, hh0_inv⟩ := shake256_default_spec
  obtain ⟨h1, hh1, hh1_inv⟩ := shake256_update_spec hh0_inv (Array.to_slice pk_seed)
  obtain ⟨h2, hh2, hh2_inv⟩ := shake256_update_spec hh1_inv adrsS
  obtain ⟨h3, hh3, hh3_inv⟩ := shake256_update_spec hh2_inv (Array.to_slice m)
  let out0 : Array Std.U8 16#usize := Array.repeat 16#usize 0#u8
  obtain ⟨s6, hs6, hs6_len, hs6_eq⟩ := shake256_finalize_xof_into_spec hh3_inv (Array.to_slice out0)
  refine ⟨out0.from_slice s6, ?_, ?_⟩
  · unfold slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.f
      Aeneas.Std.Mono.ha_as_slice
      slh_dsa.hashes.shake.ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.direct
    rw [bind_ok]
    have h16 : typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE = 16#usize := by
      unfold typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
    have hdiv : (16#usize / 8#usize : Result Usize) = ok 2#usize := by
      obtain ⟨u, hu, huv⟩ := of_wp (e := 16#usize / 8#usize) (P := fun u => u.val = 2) (by step; omega)
      rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
    have ha_def : (Aeneas.Std.Mono.ha_default : Result (Array Std.U8 16#usize)) =
        ok (Array.repeat 16#usize 0#u8) := by
      simp only [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default, bind_ok]
    simp only [h16, hdiv, hh0, ha_def, bind_ok]
    rw [store_pk_seed_bind pk_seed ht hinv]
    unfold digest.Update.chain.default SharedSliceU8.Insts.CoreConvertAsRefSliceU8.as_ref
    rw [bind_ok, hh1, bind_ok]
    unfold slh_dsa.address.ForsTree.Insts.CoreConvertAsRefSliceU8.as_ref
    rw [hadrsS, bind_ok, bind_ok, hh2, bind_ok]
    unfold ArraySharedSliceU81.Insts.CoreIterTraitsCollectIntoIterator.into_iter
    rw [bind_ok]
    have hloop : slh_dsa.hashes.shake.ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.direct_loop
        { rem := [Array.to_slice m] } h2 = ok h3 := by
      unfold slh_dsa.hashes.shake.ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.direct_loop
      apply loop_step_cont (a' := ({ rem := [] }, h3))
      · dsimp only
        unfold slh_dsa.hashes.shake.ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.direct_loop.body
          core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
        rw [bind_ok_pair]; dsimp only; rw [hh3, bind_ok]
      · apply loop_step_done; dsimp only
        unfold slh_dsa.hashes.shake.ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.direct_loop.body
          core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
        rw [bind_ok_pair]
    simp only [Array.make, Array.from_val]
    rw [hloop, bind_ok]
    unfold Aeneas.Std.Mono.ha_as_mut_slice Array.to_slice_mut
    rw [bind_ok_pair, hs6, bind_ok]
  · have hfrom : (out0.from_slice s6).val = s6.val := by
      unfold Array.from_slice
      rw [dite_eq_left (by simpa [out0, Array.to_slice, Slice.from_val] using hs6_len)]
      simp [Array.from_val]
    have hba : listU8ToByteArray (out0.from_slice s6).val =
        VCVio.Algorithms.Keccak.shake256
          (bytesToByteArray (arrayToBytes pk_seed) ++ shakeAddress vAdrs ++ bytesToByteArray (arrayToBytes m)) 16 := by
      rw [hfrom, hs6_eq]
      have hlen16 : (Array.to_slice out0).val.length = 16 := by simp [out0, Array.to_slice, Slice.from_val]
      rw [hlen16, ByteArray.empty_append, hadrs_ba]
      simp only [Array.to_slice, Slice.from_val, listU8ToByteArray_eq_bytesToByteArray]
    exact arrayToBytes_eq_byteArrayPrefixOrZero (out0.from_slice s6) _ hba

theorem f_1_refines_vcvio (pk_seed : Array Std.U8 16#usize) (ht : slh_dsa.hashes.shake.Shake)
    (hinv : ShakeSuiteInv pk_seed ht) (adrs : slh_dsa.address.WotsHash)
    (m : Array Std.U8 16#usize) (vAdrs : Adrs)
    (hadrs : ∀ s, zerocopy.IntoBytes.as_bytes_4.default adrs = ok s → listU8ToByteArray s.val = shakeAddress vAdrs) :
    ∃ out : Array Std.U8 16#usize,
      slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.f_1 ht adrs m = ok out ∧
      arrayToBytes out = shakeF (arrayToBytes pk_seed) vAdrs (arrayToBytes m) := by
  obtain ⟨adrsS, hadrsS⟩ : ∃ s, zerocopy.IntoBytes.as_bytes_4.default adrs = ok s := ⟨_, rfl⟩
  have hadrs_ba := hadrs adrsS hadrsS
  obtain ⟨h0, hh0, hh0_inv⟩ := shake256_default_spec
  obtain ⟨h1, hh1, hh1_inv⟩ := shake256_update_spec hh0_inv (Array.to_slice pk_seed)
  obtain ⟨h2, hh2, hh2_inv⟩ := shake256_update_spec hh1_inv adrsS
  obtain ⟨h3, hh3, hh3_inv⟩ := shake256_update_spec hh2_inv (Array.to_slice m)
  let out0 : Array Std.U8 16#usize := Array.repeat 16#usize 0#u8
  obtain ⟨s6, hs6, hs6_len, hs6_eq⟩ := shake256_finalize_xof_into_spec hh3_inv (Array.to_slice out0)
  refine ⟨out0.from_slice s6, ?_, ?_⟩
  · unfold slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.f_1
      Aeneas.Std.Mono.ha_as_slice
      slh_dsa.hashes.shake.ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.direct_3
    rw [bind_ok]
    have h16 : typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE = 16#usize := by
      unfold typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
    have hdiv : (16#usize / 8#usize : Result Usize) = ok 2#usize := by
      obtain ⟨u, hu, huv⟩ := of_wp (e := 16#usize / 8#usize) (P := fun u => u.val = 2) (by step; omega)
      rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
    have ha_def : (Aeneas.Std.Mono.ha_default : Result (Array Std.U8 16#usize)) =
        ok (Array.repeat 16#usize 0#u8) := by
      simp only [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default, bind_ok]
    simp only [h16, hdiv, hh0, ha_def, bind_ok]
    rw [store_pk_seed_bind pk_seed ht hinv]
    unfold digest.Update.chain.default SharedSliceU8.Insts.CoreConvertAsRefSliceU8.as_ref
    rw [bind_ok, hh1, bind_ok]
    unfold slh_dsa.address.WotsHash.Insts.CoreConvertAsRefSliceU8.as_ref
    rw [hadrsS, bind_ok, bind_ok, hh2, bind_ok]
    unfold ArraySharedSliceU81.Insts.CoreIterTraitsCollectIntoIterator.into_iter
    rw [bind_ok]
    have hloop : slh_dsa.hashes.shake.ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.direct_3_loop
        { rem := [Array.to_slice m] } h2 = ok h3 := by
      unfold slh_dsa.hashes.shake.ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.direct_3_loop
      apply loop_step_cont (a' := ({ rem := [] }, h3))
      · dsimp only
        unfold slh_dsa.hashes.shake.ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.direct_3_loop.body
          core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
        rw [bind_ok_pair]; dsimp only; rw [hh3, bind_ok]
      · apply loop_step_done; dsimp only
        unfold slh_dsa.hashes.shake.ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.direct_3_loop.body
          core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
        rw [bind_ok_pair]
    simp only [Array.make, Array.from_val]
    rw [hloop, bind_ok]
    unfold Aeneas.Std.Mono.ha_as_mut_slice Array.to_slice_mut
    rw [bind_ok_pair, hs6, bind_ok]
  · have hfrom : (out0.from_slice s6).val = s6.val := by
      unfold Array.from_slice
      rw [dite_eq_left (by simpa [out0, Array.to_slice, Slice.from_val] using hs6_len)]
      simp [Array.from_val]
    have hba : listU8ToByteArray (out0.from_slice s6).val =
        VCVio.Algorithms.Keccak.shake256
          (bytesToByteArray (arrayToBytes pk_seed) ++ shakeAddress vAdrs ++ bytesToByteArray (arrayToBytes m)) 16 := by
      rw [hfrom, hs6_eq]
      have hlen16 : (Array.to_slice out0).val.length = 16 := by simp [out0, Array.to_slice, Slice.from_val]
      rw [hlen16, ByteArray.empty_append, hadrs_ba]
      simp only [Array.to_slice, Slice.from_val, listU8ToByteArray_eq_bytesToByteArray]
    exact arrayToBytes_eq_byteArrayPrefixOrZero (out0.from_slice s6) _ hba

theorem h_refines_vcvio (pk_seed : Array Std.U8 16#usize) (ht : slh_dsa.hashes.shake.Shake)
    (hinv : ShakeSuiteInv pk_seed ht) (adrs : slh_dsa.address.ForsTree)
    (m1 m2 : Array Std.U8 16#usize) (vAdrs : Adrs)
    (hadrs : ∀ s, zerocopy.IntoBytes.as_bytes_1.default adrs = ok s → listU8ToByteArray s.val = shakeAddress vAdrs) :
    ∃ out : Array Std.U8 16#usize,
      slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.h ht adrs m1 m2 = ok out ∧
      arrayToBytes out = shakeH (arrayToBytes pk_seed) vAdrs (arrayToBytes m1) (arrayToBytes m2) := by
  obtain ⟨adrsS, hadrsS⟩ : ∃ s, zerocopy.IntoBytes.as_bytes_1.default adrs = ok s := ⟨_, rfl⟩
  have hadrs_ba := hadrs adrsS hadrsS
  obtain ⟨h0, hh0, hh0_inv⟩ := shake256_default_spec
  obtain ⟨h1, hh1, hh1_inv⟩ := shake256_update_spec hh0_inv (Array.to_slice pk_seed)
  obtain ⟨h2, hh2, hh2_inv⟩ := shake256_update_spec hh1_inv adrsS
  obtain ⟨h3, hh3, hh3_inv⟩ := shake256_update_spec hh2_inv (Array.to_slice m1)
  obtain ⟨h4, hh4, hh4_inv⟩ := shake256_update_spec hh3_inv (Array.to_slice m2)
  let out0 : Array Std.U8 16#usize := Array.repeat 16#usize 0#u8
  obtain ⟨s6, hs6, hs6_len, hs6_eq⟩ := shake256_finalize_xof_into_spec hh4_inv (Array.to_slice out0)
  refine ⟨out0.from_slice s6, ?_, ?_⟩
  · unfold slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.h
      Aeneas.Std.Mono.ha_as_slice
      slh_dsa.hashes.shake.ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.direct_1
    rw [bind_ok, bind_ok]
    have h16 : typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE = 16#usize := by
      unfold typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
    have hdiv : (16#usize / 8#usize : Result Usize) = ok 2#usize := by
      obtain ⟨u, hu, huv⟩ := of_wp (e := 16#usize / 8#usize) (P := fun u => u.val = 2) (by step; omega)
      rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
    have ha_def : (Aeneas.Std.Mono.ha_default : Result (Array Std.U8 16#usize)) =
        ok (Array.repeat 16#usize 0#u8) := by
      simp only [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default, bind_ok]
    simp only [h16, hdiv, hh0, ha_def, bind_ok]
    rw [store_pk_seed_bind pk_seed ht hinv]
    unfold digest.Update.chain.default SharedSliceU8.Insts.CoreConvertAsRefSliceU8.as_ref
    rw [bind_ok, hh1, bind_ok]
    unfold slh_dsa.address.ForsTree.Insts.CoreConvertAsRefSliceU8.as_ref
    rw [hadrsS, bind_ok, bind_ok, hh2, bind_ok]
    unfold ArraySharedSliceU82.Insts.CoreIterTraitsCollectIntoIterator.into_iter
    rw [bind_ok]
    have hloop : slh_dsa.hashes.shake.ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.direct_1_loop
        { rem := [Array.to_slice m1, Array.to_slice m2] } h2 = ok h4 := by
      unfold slh_dsa.hashes.shake.ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.direct_1_loop
      apply loop_step_cont (a' := ({ rem := [Array.to_slice m2] }, h3))
      · dsimp only
        unfold slh_dsa.hashes.shake.ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.direct_1_loop.body
          core.array.iter.IntoIter_1.Insts.CoreIterTraitsIteratorIterator.next
        rw [bind_ok_pair]; dsimp only; rw [hh3, bind_ok]
      · apply loop_step_cont (a' := ({ rem := [] }, h4))
        · dsimp only
          unfold slh_dsa.hashes.shake.ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.direct_1_loop.body
            core.array.iter.IntoIter_1.Insts.CoreIterTraitsIteratorIterator.next
          rw [bind_ok_pair]; dsimp only; rw [hh4, bind_ok]
        · apply loop_step_done; dsimp only
          unfold slh_dsa.hashes.shake.ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.direct_1_loop.body
            core.array.iter.IntoIter_1.Insts.CoreIterTraitsIteratorIterator.next
          rw [bind_ok_pair]
    simp only [Array.make, Array.from_val]
    rw [hloop, bind_ok]
    unfold Aeneas.Std.Mono.ha_as_mut_slice Array.to_slice_mut
    rw [bind_ok_pair, hs6, bind_ok]
  · have hfrom : (out0.from_slice s6).val = s6.val := by
      unfold Array.from_slice
      rw [dite_eq_left (by simpa [out0, Array.to_slice, Slice.from_val] using hs6_len)]
      simp [Array.from_val]
    have hba : listU8ToByteArray (out0.from_slice s6).val =
        VCVio.Algorithms.Keccak.shake256
          (bytesToByteArray (arrayToBytes pk_seed) ++ shakeAddress vAdrs ++
            bytesToByteArray (arrayToBytes m1) ++ bytesToByteArray (arrayToBytes m2)) 16 := by
      rw [hfrom, hs6_eq]
      have hlen16 : (Array.to_slice out0).val.length = 16 := by simp [out0, Array.to_slice, Slice.from_val]
      rw [hlen16, ByteArray.empty_append, hadrs_ba]
      simp only [Array.to_slice, Slice.from_val, listU8ToByteArray_eq_bytesToByteArray]
    exact arrayToBytes_eq_byteArrayPrefixOrZero (out0.from_slice s6) _ hba

theorem h_1_refines_vcvio (pk_seed : Array Std.U8 16#usize) (ht : slh_dsa.hashes.shake.Shake)
    (hinv : ShakeSuiteInv pk_seed ht) (adrs : slh_dsa.address.HashTree)
    (m1 m2 : Array Std.U8 16#usize) (vAdrs : Adrs)
    (hadrs : ∀ s, zerocopy.IntoBytes.as_bytes_3.default adrs = ok s → listU8ToByteArray s.val = shakeAddress vAdrs) :
    ∃ out : Array Std.U8 16#usize,
      slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.h_1 ht adrs m1 m2 = ok out ∧
      arrayToBytes out = shakeH (arrayToBytes pk_seed) vAdrs (arrayToBytes m1) (arrayToBytes m2) := by
  obtain ⟨adrsS, hadrsS⟩ : ∃ s, zerocopy.IntoBytes.as_bytes_3.default adrs = ok s := ⟨_, rfl⟩
  have hadrs_ba := hadrs adrsS hadrsS
  obtain ⟨h0, hh0, hh0_inv⟩ := shake256_default_spec
  obtain ⟨h1, hh1, hh1_inv⟩ := shake256_update_spec hh0_inv (Array.to_slice pk_seed)
  obtain ⟨h2, hh2, hh2_inv⟩ := shake256_update_spec hh1_inv adrsS
  obtain ⟨h3, hh3, hh3_inv⟩ := shake256_update_spec hh2_inv (Array.to_slice m1)
  obtain ⟨h4, hh4, hh4_inv⟩ := shake256_update_spec hh3_inv (Array.to_slice m2)
  let out0 : Array Std.U8 16#usize := Array.repeat 16#usize 0#u8
  obtain ⟨s6, hs6, hs6_len, hs6_eq⟩ := shake256_finalize_xof_into_spec hh4_inv (Array.to_slice out0)
  refine ⟨out0.from_slice s6, ?_, ?_⟩
  · unfold slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.h_1
      Aeneas.Std.Mono.ha_as_slice
      slh_dsa.hashes.shake.ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.direct_2
    rw [bind_ok, bind_ok]
    have h16 : typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE = 16#usize := by
      unfold typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
    have hdiv : (16#usize / 8#usize : Result Usize) = ok 2#usize := by
      obtain ⟨u, hu, huv⟩ := of_wp (e := 16#usize / 8#usize) (P := fun u => u.val = 2) (by step; omega)
      rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
    have ha_def : (Aeneas.Std.Mono.ha_default : Result (Array Std.U8 16#usize)) =
        ok (Array.repeat 16#usize 0#u8) := by
      simp only [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default, bind_ok]
    simp only [h16, hdiv, hh0, ha_def, bind_ok]
    rw [store_pk_seed_bind pk_seed ht hinv]
    unfold digest.Update.chain.default SharedSliceU8.Insts.CoreConvertAsRefSliceU8.as_ref
    rw [bind_ok, hh1, bind_ok]
    unfold slh_dsa.address.HashTree.Insts.CoreConvertAsRefSliceU8.as_ref
    rw [hadrsS, bind_ok, bind_ok, hh2, bind_ok]
    unfold ArraySharedSliceU82.Insts.CoreIterTraitsCollectIntoIterator.into_iter
    rw [bind_ok]
    have hloop : slh_dsa.hashes.shake.ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.direct_2_loop
        { rem := [Array.to_slice m1, Array.to_slice m2] } h2 = ok h4 := by
      unfold slh_dsa.hashes.shake.ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.direct_2_loop
      apply loop_step_cont (a' := ({ rem := [Array.to_slice m2] }, h3))
      · dsimp only
        unfold slh_dsa.hashes.shake.ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.direct_2_loop.body
          core.array.iter.IntoIter_1.Insts.CoreIterTraitsIteratorIterator.next
        rw [bind_ok_pair]; dsimp only; rw [hh3, bind_ok]
      · apply loop_step_cont (a' := ({ rem := [] }, h4))
        · dsimp only
          unfold slh_dsa.hashes.shake.ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.direct_2_loop.body
            core.array.iter.IntoIter_1.Insts.CoreIterTraitsIteratorIterator.next
          rw [bind_ok_pair]; dsimp only; rw [hh4, bind_ok]
        · apply loop_step_done; dsimp only
          unfold slh_dsa.hashes.shake.ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.direct_2_loop.body
            core.array.iter.IntoIter_1.Insts.CoreIterTraitsIteratorIterator.next
          rw [bind_ok_pair]
    simp only [Array.make, Array.from_val]
    rw [hloop, bind_ok]
    unfold Aeneas.Std.Mono.ha_as_mut_slice Array.to_slice_mut
    rw [bind_ok_pair, hs6, bind_ok]
  · have hfrom : (out0.from_slice s6).val = s6.val := by
      unfold Array.from_slice
      rw [dite_eq_left (by simpa [out0, Array.to_slice, Slice.from_val] using hs6_len)]
      simp [Array.from_val]
    have hba : listU8ToByteArray (out0.from_slice s6).val =
        VCVio.Algorithms.Keccak.shake256
          (bytesToByteArray (arrayToBytes pk_seed) ++ shakeAddress vAdrs ++
            bytesToByteArray (arrayToBytes m1) ++ bytesToByteArray (arrayToBytes m2)) 16 := by
      rw [hfrom, hs6_eq]
      have hlen16 : (Array.to_slice out0).val.length = 16 := by simp [out0, Array.to_slice, Slice.from_val]
      rw [hlen16, ByteArray.empty_append, hadrs_ba]
      simp only [Array.to_slice, Slice.from_val, listU8ToByteArray_eq_bytesToByteArray]
    exact arrayToBytes_eq_byteArrayPrefixOrZero (out0.from_slice s6) _ hba

theorem t_refines_vcvio (pk_seed : Array Std.U8 16#usize) (ht : slh_dsa.hashes.shake.Shake)
    (hinv : ShakeSuiteInv pk_seed ht) (adrs : slh_dsa.address.ForsRoots)
    (m : Array (Array Std.U8 16#usize) 14#usize) (vAdrs : Adrs)
    (hadrs : ∀ s, zerocopy.IntoBytes.as_bytes.default adrs = ok s → listU8ToByteArray s.val = shakeAddress vAdrs) :
    ∃ out : Array Std.U8 16#usize,
      slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.t ht adrs m = ok out ∧
      arrayToBytes out = shakeTl (arrayToBytes pk_seed) vAdrs (m.val.map arrayToBytes) := by
  obtain ⟨adrsS, hadrsS⟩ : ∃ s, zerocopy.IntoBytes.as_bytes.default adrs = ok s := ⟨_, rfl⟩
  have hadrs_ba := hadrs adrsS hadrsS
  obtain ⟨h0, hh0, hh0_inv⟩ := shake256_default_spec
  obtain ⟨h1, hh1, hh1_inv⟩ := shake256_update_spec hh0_inv (Array.to_slice pk_seed)
  obtain ⟨h2, hh2, hh2_inv⟩ := shake256_update_spec hh1_inv adrsS
  have htloop : ∀ (rem : Nat) (i0 : Usize) (acc : ByteArray) (hs : _root_.slh_dsa_extract_harness.shake.Shake),
      i0.val + rem = 14 → Shake256AbsorbingInv acc hs →
      ∃ hs', slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.t_loop m hs i0 = ok hs' ∧
        Shake256AbsorbingInv (acc ++ concatBytes ((m.val.drop i0.val).map arrayToBytes)) hs' := by
    intro rem; induction rem with
    | zero =>
      intro i0 acc hs hi0 hinv'
      refine ⟨hs, ?_, ?_⟩
      · unfold slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.t_loop
        apply loop_step_done; dsimp only
        unfold slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.t_loop.body
          Aeneas.Std.Mono.ha_as_slice
        rw [bind_ok]; dsimp only
        rw [if_neg (by show ¬(i0.val < (Slice.len (Array.to_slice m)).val); simp [Slice.len_val, Array.to_slice, Slice.from_val, m.property]; omega)]
      · have hdrop : m.val.drop i0.val = [] := List.drop_eq_nil_iff.mpr (by rw [m.property]; show 14 ≤ i0.val; omega)
        simp [hdrop, concatBytes, hinv']
    | succ rem ih =>
      intro i0 acc hs hi0 hinv'
      have hilt : i0.val < 14 := by omega
      set i1 : Usize := ⟨BitVec.ofNat System.Platform.numBits (i0.val + 1)⟩
      have hi1_val : i1.val = i0.val + 1 := by
        change (BitVec.ofNat System.Platform.numBits (i0.val + 1)).toNat = i0.val + 1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with hnb | hnb <;> rw [hnb] <;> omega)]
      set elem := m.val[i0.val]'(by rw [m.property]; exact hilt)
      have hidx : Aeneas.Std.Mono.ha_index_usize m i0 = ok elem := by
        unfold Aeneas.Std.Mono.ha_index_usize
        obtain ⟨u, hu, heq⟩ := of_wp (e := Array.index_usize m i0) (P := fun u => u = elem) (by step; assumption)
        rw [hu, heq]
      have hadd : (i0 + 1#usize : Result Usize) = ok i1 := by
        obtain ⟨u, hu, huv⟩ := of_wp (e := i0 + 1#usize) (P := fun u => u.val = i0.val + 1) (by step; omega)
        rw [hu]; congr 1; exact UScalar.eq_of_val_eq (by omega)
      obtain ⟨hs1, hhs1, hhs1_inv⟩ := shake256_update_spec hinv' (Array.to_slice elem)
      obtain ⟨hs', hhs', hhs'_inv⟩ := ih i1 _ hs1 (by omega) hhs1_inv
      refine ⟨hs', ?_, ?_⟩
      · unfold slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.t_loop
        apply loop_step_cont (a' := (hs1, i1))
        · dsimp only; unfold slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.t_loop.body
            Aeneas.Std.Mono.ha_as_slice
          rw [bind_ok]; dsimp only
          rw [if_pos (by show i0.val < (Slice.len (Array.to_slice m)).val; simp [Slice.len_val, Array.to_slice, Slice.from_val, m.property]; omega)]
          rw [hidx, bind_ok, bind_ok, hhs1, bind_ok, hadd, bind_ok]
        · exact hhs'
      · have hdrop : m.val.drop i0.val = elem :: m.val.drop i1.val := by
          rw [hi1_val]; exact List.drop_eq_getElem_cons (by rw [m.property]; exact hilt)
        have hcat : concatBytes ((m.val.drop i0.val).map arrayToBytes) =
            bytesToByteArray (arrayToBytes elem) ++ concatBytes ((m.val.drop i1.val).map arrayToBytes) := by
          rw [hdrop, List.map_cons]; unfold concatBytes
          simp only [List.foldl_cons, ByteArray.empty_append]
          exact foldl_ba_append bytesToByteArray ((m.val.drop i1.val).map arrayToBytes) (bytesToByteArray (arrayToBytes elem))
        rw [hcat, ← ByteArray.append_assoc]
        simpa [Array.to_slice, Slice.from_val, listU8ToByteArray_eq_bytesToByteArray] using hhs'_inv
  obtain ⟨h3, hh3, hh3_inv⟩ := htloop 14 0#usize _ h2 (by decide) hh2_inv
  let out0 : Array Std.U8 16#usize := Array.repeat 16#usize 0#u8
  obtain ⟨s6, hs6, hs6_len, hs6_eq⟩ := shake256_finalize_xof_into_spec hh3_inv (Array.to_slice out0)
  refine ⟨out0.from_slice s6, ?_, ?_⟩
  · unfold slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.t
    have h16 : typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE = 16#usize := by
      unfold typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
    have hdiv : (16#usize / 8#usize : Result Usize) = ok 2#usize := by
      obtain ⟨u, hu, huv⟩ := of_wp (e := 16#usize / 8#usize) (P := fun u => u.val = 2) (by step; omega)
      rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
    have ha_def : (Aeneas.Std.Mono.ha_default : Result (Array Std.U8 16#usize)) =
        ok (Array.repeat 16#usize 0#u8) := by
      simp only [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default, bind_ok]
    simp only [h16, hdiv, hh0, ha_def, bind_ok]
    rw [store_pk_seed_bind pk_seed ht hinv]
    unfold digest.Update.chain.default SharedSliceU8.Insts.CoreConvertAsRefSliceU8.as_ref
    rw [bind_ok, hh1, bind_ok]
    unfold slh_dsa.address.ForsRoots.Insts.CoreConvertAsRefSliceU8.as_ref
    rw [hadrsS, bind_ok, bind_ok, hh2, bind_ok, hh3, bind_ok]
    unfold Aeneas.Std.Mono.ha_as_mut_slice Array.to_slice_mut
    rw [bind_ok_pair, hs6, bind_ok]
  · have hfrom : (out0.from_slice s6).val = s6.val := by
      unfold Array.from_slice
      rw [dite_eq_left (by simpa [out0, Array.to_slice, Slice.from_val] using hs6_len)]
      simp [Array.from_val]
    have hba : listU8ToByteArray (out0.from_slice s6).val =
        VCVio.Algorithms.Keccak.shake256
          (bytesToByteArray (arrayToBytes pk_seed) ++ shakeAddress vAdrs ++
            concatBytes (m.val.map arrayToBytes)) 16 := by
      rw [hfrom, hs6_eq]
      have hlen16 : (Array.to_slice out0).val.length = 16 := by simp [out0, Array.to_slice, Slice.from_val]
      rw [hlen16, ByteArray.empty_append, hadrs_ba]
      simp only [Array.to_slice, Slice.from_val, listU8ToByteArray_eq_bytesToByteArray]
      rfl
    exact arrayToBytes_eq_byteArrayPrefixOrZero (out0.from_slice s6) _ hba

theorem t_1_refines_vcvio (pk_seed : Array Std.U8 16#usize) (ht : slh_dsa.hashes.shake.Shake)
    (hinv : ShakeSuiteInv pk_seed ht) (adrs : slh_dsa.address.WotsPk)
    (m : Array (Array Std.U8 16#usize) 35#usize) (vAdrs : Adrs)
    (hadrs : ∀ s, zerocopy.IntoBytes.as_bytes_2.default adrs = ok s → listU8ToByteArray s.val = shakeAddress vAdrs) :
    ∃ out : Array Std.U8 16#usize,
      slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.t_1 ht adrs m = ok out ∧
      arrayToBytes out = shakeTl (arrayToBytes pk_seed) vAdrs (m.val.map arrayToBytes) := by
  obtain ⟨adrsS, hadrsS⟩ : ∃ s, zerocopy.IntoBytes.as_bytes_2.default adrs = ok s := ⟨_, rfl⟩
  have hadrs_ba := hadrs adrsS hadrsS
  obtain ⟨h0, hh0, hh0_inv⟩ := shake256_default_spec
  obtain ⟨h1, hh1, hh1_inv⟩ := shake256_update_spec hh0_inv (Array.to_slice pk_seed)
  obtain ⟨h2, hh2, hh2_inv⟩ := shake256_update_spec hh1_inv adrsS
  have htloop : ∀ (rem : Nat) (i0 : Usize) (acc : ByteArray) (hs : _root_.slh_dsa_extract_harness.shake.Shake),
      i0.val + rem = 35 → Shake256AbsorbingInv acc hs →
      ∃ hs', slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.t_loop_1 m hs i0 = ok hs' ∧
        Shake256AbsorbingInv (acc ++ concatBytes ((m.val.drop i0.val).map arrayToBytes)) hs' := by
    intro rem; induction rem with
    | zero =>
      intro i0 acc hs hi0 hinv'
      refine ⟨hs, ?_, ?_⟩
      · unfold slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.t_loop_1
        apply loop_step_done; dsimp only
        unfold slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.t_loop.body_1
          Aeneas.Std.Mono.ha_as_slice
        rw [bind_ok]; dsimp only
        rw [if_neg (by show ¬(i0.val < (Slice.len (Array.to_slice m)).val); simp [Slice.len_val, Array.to_slice, Slice.from_val, m.property]; omega)]
      · have hdrop : m.val.drop i0.val = [] := List.drop_eq_nil_iff.mpr (by rw [m.property]; show 35 ≤ i0.val; omega)
        simp [hdrop, concatBytes, hinv']
    | succ rem ih =>
      intro i0 acc hs hi0 hinv'
      have hilt : i0.val < 35 := by omega
      set i1 : Usize := ⟨BitVec.ofNat System.Platform.numBits (i0.val + 1)⟩
      have hi1_val : i1.val = i0.val + 1 := by
        change (BitVec.ofNat System.Platform.numBits (i0.val + 1)).toNat = i0.val + 1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with hnb | hnb <;> rw [hnb] <;> omega)]
      set elem := m.val[i0.val]'(by rw [m.property]; exact hilt)
      have hidx : Aeneas.Std.Mono.ha_index_usize m i0 = ok elem := by
        unfold Aeneas.Std.Mono.ha_index_usize
        obtain ⟨u, hu, heq⟩ := of_wp (e := Array.index_usize m i0) (P := fun u => u = elem) (by step; assumption)
        rw [hu, heq]
      have hadd : (i0 + 1#usize : Result Usize) = ok i1 := by
        obtain ⟨u, hu, huv⟩ := of_wp (e := i0 + 1#usize) (P := fun u => u.val = i0.val + 1) (by step; omega)
        rw [hu]; congr 1; exact UScalar.eq_of_val_eq (by omega)
      obtain ⟨hs1, hhs1, hhs1_inv⟩ := shake256_update_spec hinv' (Array.to_slice elem)
      obtain ⟨hs', hhs', hhs'_inv⟩ := ih i1 _ hs1 (by omega) hhs1_inv
      refine ⟨hs', ?_, ?_⟩
      · unfold slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.t_loop_1
        apply loop_step_cont (a' := (hs1, i1))
        · dsimp only; unfold slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.t_loop.body_1
            Aeneas.Std.Mono.ha_as_slice
          rw [bind_ok]; dsimp only
          rw [if_pos (by show i0.val < (Slice.len (Array.to_slice m)).val; simp [Slice.len_val, Array.to_slice, Slice.from_val, m.property]; omega)]
          rw [hidx, bind_ok, bind_ok, hhs1, bind_ok, hadd, bind_ok]
        · exact hhs'
      · have hdrop : m.val.drop i0.val = elem :: m.val.drop i1.val := by
          rw [hi1_val]; exact List.drop_eq_getElem_cons (by rw [m.property]; exact hilt)
        have hcat : concatBytes ((m.val.drop i0.val).map arrayToBytes) =
            bytesToByteArray (arrayToBytes elem) ++ concatBytes ((m.val.drop i1.val).map arrayToBytes) := by
          rw [hdrop, List.map_cons]; unfold concatBytes
          simp only [List.foldl_cons, ByteArray.empty_append]
          exact foldl_ba_append bytesToByteArray ((m.val.drop i1.val).map arrayToBytes) (bytesToByteArray (arrayToBytes elem))
        rw [hcat, ← ByteArray.append_assoc]
        simpa [Array.to_slice, Slice.from_val, listU8ToByteArray_eq_bytesToByteArray] using hhs'_inv
  obtain ⟨h3, hh3, hh3_inv⟩ := htloop 35 0#usize _ h2 (by decide) hh2_inv
  let out0 : Array Std.U8 16#usize := Array.repeat 16#usize 0#u8
  obtain ⟨s6, hs6, hs6_len, hs6_eq⟩ := shake256_finalize_xof_into_spec hh3_inv (Array.to_slice out0)
  refine ⟨out0.from_slice s6, ?_, ?_⟩
  · unfold slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.t_1
    have h16 : typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE = 16#usize := by
      unfold typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
    have hdiv : (16#usize / 8#usize : Result Usize) = ok 2#usize := by
      obtain ⟨u, hu, huv⟩ := of_wp (e := 16#usize / 8#usize) (P := fun u => u.val = 2) (by step; omega)
      rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
    have ha_def : (Aeneas.Std.Mono.ha_default : Result (Array Std.U8 16#usize)) =
        ok (Array.repeat 16#usize 0#u8) := by
      simp only [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default, bind_ok]
    simp only [h16, hdiv, hh0, ha_def, bind_ok]
    rw [store_pk_seed_bind pk_seed ht hinv]
    unfold digest.Update.chain.default SharedSliceU8.Insts.CoreConvertAsRefSliceU8.as_ref
    rw [bind_ok, hh1, bind_ok]
    unfold slh_dsa.address.WotsPk.Insts.CoreConvertAsRefSliceU8.as_ref
    rw [hadrsS, bind_ok, bind_ok, hh2, bind_ok, hh3, bind_ok]
    unfold Aeneas.Std.Mono.ha_as_mut_slice Array.to_slice_mut
    rw [bind_ok_pair, hs6, bind_ok]
  · have hfrom : (out0.from_slice s6).val = s6.val := by
      unfold Array.from_slice
      rw [dite_eq_left (by simpa [out0, Array.to_slice, Slice.from_val] using hs6_len)]
      simp [Array.from_val]
    have hba : listU8ToByteArray (out0.from_slice s6).val =
        VCVio.Algorithms.Keccak.shake256
          (bytesToByteArray (arrayToBytes pk_seed) ++ shakeAddress vAdrs ++
            concatBytes (m.val.map arrayToBytes)) 16 := by
      rw [hfrom, hs6_eq]
      have hlen16 : (Array.to_slice out0).val.length = 16 := by simp [out0, Array.to_slice, Slice.from_val]
      rw [hlen16, ByteArray.empty_append, hadrs_ba]
      simp only [Array.to_slice, Slice.from_val, listU8ToByteArray_eq_bytesToByteArray]
      rfl
    exact arrayToBytes_eq_byteArrayPrefixOrZero (out0.from_slice s6) _ hba

end SlhDsaExtracted.HashSuiteSpec
