import SlhDsaGateB.Permutation
import SlhDsaGateB.Primitives

/-! Byte-stream and padding invariants for SHAKE256. The pad and callback proofs
are adapted from SlhDsaExtracted.ShakeSpec. -/
set_option maxHeartbeats 1500000
set_option linter.internalConstructors false
open Aeneas Aeneas.Std Result
open slh_dsa_gate_b
open Spec.Keccak

namespace SlhDsaGateB.Sponge
variable (c : Calls)

private theorem usize_mul_ok (a b : Std.Usize) (h : a.val * b.val ≤ Std.Usize.max) :
    ∃ c : Std.Usize, (a * b : Result Std.Usize) = ok c ∧ c.val = a.val * b.val := by
  change ∃ c, UScalar.mul a b = ok c ∧ c.val = a.val * b.val
  unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt ofOption UScalar.check_bounds
  have hcb : decide (a.val * b.val < 2 ^ UScalarTy.Usize.numBits) = true := by
    simp only [decide_eq_true_eq]; scalar_tac
  rw [dite_eq_left hcb]
  exact ⟨_, rfl, by simp [UScalar.ofNatCore_val_eq]⟩

private theorem lane_cases (n : Nat) (h : n < 17) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega

-- Algebraic view for the proof of the extracted two padding writes only.
private def padXor (state : Array Std.U64 25#usize) (pos : Nat) (b : Std.U8) : Array Std.U64 25#usize :=
  let wordIdx := pos / 8
  let byteShift := (pos % 8) * 8
  let mask : BitVec 64 := BitVec.ofNat 64 (b.val <<< byteShift)
  let newVal := state.val.mapIdx fun i w => if i = wordIdx then ⟨w.bv ^^^ mask⟩ else w
  Array.from newVal (by simp [newVal, state.property])

private theorem lanes_padXor (st : Array Std.U64 25#usize) (p : Nat)
    (h : p < 136) (b : Std.U8) :
    lanes (padXor st p b) = xorByte (lanes st) p (u8ToByte b) := by
  have hmap : ∀ (j : Nat), j < 17 → ∀ (mask : BitVec 64),
      lanes (Array.from (st.val.mapIdx fun i w => if i = j then ⟨(show BitVec 64 from w.bv) ^^^ mask⟩ else w)
        (by simp [st.property])) =
      (lanes st).set j ((lanes st).get j ^^^ mask) := by
    intro j hj mask
    simp only [lanes, Array.from_val, List.getElem_mapIdx]
    rcases lane_cases j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  unfold xorByte padXor
  rw [hmap _ (by omega)]
  have he : BitVec.ofNat 64 (b.val <<< (p % 8 * 8)) =
      (BitVec.ofNat 64 (u8ToByte b).toNat <<< (8 * (p % 8))) := by
    apply BitVec.eq_of_toNat_eq
    rw [Nat.mul_comm, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show (u8ToByte b).toNat < 2 ^ 64 by have := (u8ToByte b).toNat_lt; omega)]
    rfl
  rw [he]

/-- External component contracts at the actual two SpongeCursor calls. The
caller supplies the portable Keccak callback, not a replacement message hash.
Only a fresh reader and a short output are needed for SHAKE-128s. -/
structure Shake256Correct (c : Calls) : Prop where
  permutation : KeccakCorrect c.keccak_p
  absorb : ∀ perm, KeccakCorrect perm → ∀ (cur : sponge_cursor.SpongeCursor)
      (st : Array Std.U64 25#usize) (data : Slice Std.U8), cur.pos.val < 136 →
    ∃ cur' out, c.absorb_u64_le cur st perm data = ok (cur', out) ∧
      (lanes out, cur'.pos.val) =
        (data.val.map u8ToByte).foldl (absorbByte 136) (lanes st, cur.pos.val) ∧
      cur'.pos.val < 136
  squeeze : ∀ perm, KeccakCorrect perm → ∀ (st : Array Std.U64 25#usize)
      (buf : Slice Std.U8), buf.val.length < 136 →
    ∃ cur' st' out, c.squeeze_read_u64_le ⟨0#u8⟩ st perm buf = ok (cur', st', out) ∧
      out.val.length = buf.val.length ∧
      out.val.map u8ToByte = Spec.Keccak.squeeze 136 (keccakF1600 (lanes st)) 0 buf.val.length

private theorem shake136_pad_refines (self : shake.Shake) (hpos : self.cursor.pos.val < 136) :
    ∃ self1 : shake.Shake,
      shake.Shake136.pad self = ok self1 ∧
      lanes self1.state =
        xorByte (xorByte (lanes self.state) self.cursor.pos.val 0x1f) 135 0x80 := by
  have hpos_lt : self.cursor.pos.val < 2 ^ UScalarTy.Usize.numBits := by
    have := (0#usize).hBounds; scalar_tac
  set posU : Std.Usize := ⟨BitVec.ofNat UScalarTy.Usize.numBits self.cursor.pos.val⟩
  have hpos_val : posU.val = self.cursor.pos.val := by
    change (BitVec.ofNat UScalarTy.Usize.numBits self.cursor.pos.val).toNat = self.cursor.pos.val
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpos_lt]
  set wU : Std.Usize := ⟨BitVec.ofNat UScalarTy.Usize.numBits (self.cursor.pos.val / 8)⟩
  set bU : Std.Usize := ⟨BitVec.ofNat UScalarTy.Usize.numBits (self.cursor.pos.val % 8)⟩
  have hwU_val : wU.val = self.cursor.pos.val / 8 := by
    change (BitVec.ofNat UScalarTy.Usize.numBits (self.cursor.pos.val / 8)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hbU_val : bU.val = self.cursor.pos.val % 8 := by
    change (BitVec.ofNat UScalarTy.Usize.numBits (self.cursor.pos.val % 8)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hw_ok : (posU / 8#usize : Result Std.Usize) = ok wU := by
    change UScalar.div posU 8#usize = ok wU
    unfold UScalar.div; rw [ite_eq_left (by decide)]
    congr 1; apply UScalar.eq_of_val_eq
    have hdiv_nat : (BitVec.udiv posU.bv (8#usize).bv).toNat = posU.bv.toNat / (8#usize).bv.toNat :=
      BitVec.toNat_udiv
    change (BitVec.udiv posU.bv (8#usize).bv).toNat = wU.val
    rw [hdiv_nat, hwU_val]; exact congrArg (· / 8) hpos_val
  have hb_ok : (posU % 8#usize : Result Std.Usize) = ok bU := by
    change UScalar.rem posU 8#usize = ok bU
    unfold UScalar.rem; rw [ite_eq_left (by decide)]
    congr 1; apply UScalar.eq_of_val_eq
    have hmod_nat : (BitVec.umod posU.bv (8#usize).bv).toNat = posU.bv.toNat % (8#usize).bv.toNat :=
      BitVec.toNat_umod
    change (BitVec.umod posU.bv (8#usize).bv).toNat = bU.val
    rw [hmod_nat, hbU_val]; exact congrArg (· % 8) hpos_val
  obtain ⟨shU, hsh_eq, hsh_val⟩ := usize_mul_ok 8#usize bU (by have := bU.hBounds; scalar_tac)
  have hsh_val' : shU.val = 8 * (self.cursor.pos.val % 8) := by simp [hbU_val] at hsh_val; exact hsh_val
  have hpad_sh : (31#u64 <<< shU : Result Std.U64) = ok ⟨(31#u64).bv <<< shU.val⟩ := by
    change UScalar.shiftLeft 31#u64 shU = _
    unfold UScalar.shiftLeft; rw [ite_eq_left (by simp [hsh_val']; omega)]; rfl
  have hidx1 := array_index_ok self.state wU (by simp [hwU_val]; omega)
  have hmut1 := array_index_mut_ok self.state wU (by simp [hwU_val]; omega)
  have h1sh : (1#u64 <<< 63#i32 : Result Std.U64) = ok ⟨(1#u64).bv <<< 63⟩ := by
    change UScalar.shiftLeft_IScalar 1#u64 63#i32 = _
    unfold UScalar.shiftLeft_IScalar; rw [ite_eq_left (by decide)]; rfl
  have h136_div : (136#usize / 8#usize : Result Std.Usize) = ok 17#usize := by
    change UScalar.div 136#usize 8#usize = _; unfold UScalar.div; rw [ite_eq_left (by decide)]
    congr 1
  have h17_sub : (17#usize - 1#usize : Result Std.Usize) = ok 16#usize := by
    change UScalar.sub 17#usize 1#usize = _; unfold UScalar.sub; rw [ite_eq_right (by decide)]
    congr 1; apply UScalar.eq_of_val_eq
    change (BitVec.ofNat UScalarTy.Usize.numBits 16).toNat = 16
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (0#usize).hBounds; scalar_tac)]
  set padWord : Std.U64 := ⟨(31#u64).bv <<< shU.val⟩
  set a := Std.Array.set self.state wU ((self.state.val[wU.val]'(by rw [self.state.property]; simp [hwU_val]; omega)) ^^^ padWord)
  have hidx2 := array_index_ok a 16#usize (by decide)
  have hmut2 := array_index_mut_ok a 16#usize (by decide)
  set a1 := Std.Array.set a 16#usize ((a.val[16]'(by rw [a.property]; decide)) ^^^ ⟨(1#u64).bv <<< 63⟩)
  refine ⟨{ self with state := a1 }, ?_, ?_⟩
  · have hcursor : sponge_cursor.SpongeCursor136.pos self.cursor = ok posU := by
      have he : core.convert.num.FromUsizeU8.from self.cursor.pos = posU := by
        apply UScalar.eq_of_val_eq
        rw [core.convert.num.FromUsizeU8.from_val_eq, hpos_val]
      have hl : posU.val < 136 := by
        rw [hpos_val]; exact hpos
      simp [sponge_cursor.SpongeCursor136.pos, lift, he, hl, massert]
    unfold shake.Shake136.pad
    have hfrom : core.convert.num.FromU64U8.from shake.pad.SHAKE_PAD = 31#u64 := by
      unfold shake.pad.SHAKE_PAD; rfl
    apply bind_step hcursor
    apply bind_step hw_ok
    apply bind_step hb_ok
    rw [hfrom]; simp only [lift, bind_ok]
    apply bind_step hsh_eq
    apply bind_step hpad_sh
    apply bind_step hidx1
    apply bind_step hmut1
    apply bind_step h1sh
    apply bind_step h136_div
    apply bind_step h17_sub
    have h16v : (16#usize).val = 16 := rfl
    apply bind_step hidx2
    apply bind_step hmut2
    rfl
  · have ha_eq : lanes a = xorByte (lanes self.state) self.cursor.pos.val 0x1f := by
      have ha_sponge : a = padXor self.state self.cursor.pos.val 31#u8 := by
        apply Std.Array.ext
        apply List.ext_getElem
        · simp [a, Std.Array.set, padXor, Array.from_val, self.state.property]
        · intro i hi1 hi2
          simp only [a, Std.Array.set, padXor, Array.from_val, List.getElem_mapIdx, hwU_val]
          by_cases heq : i = self.cursor.pos.val / 8
          · subst heq
            rw [List.getElem_set_self, ite_eq_left rfl]
            apply UScalar.eq_of_val_eq
            have hlt25 : self.cursor.pos.val / 8 < self.state.val.length := by rw [self.state.property]; simp; omega
            change ((self.state.val[self.cursor.pos.val / 8]'hlt25).bv ^^^ padWord.bv).toNat =
              ((self.state.val[self.cursor.pos.val / 8]'hlt25).bv ^^^
                BitVec.ofNat 64 ((31#u8).val <<< (self.cursor.pos.val % 8 * 8))).toNat
            congr 2
            apply BitVec.eq_of_toNat_eq
            change ((31#u64).bv <<< shU.val).toNat = ((31#u8).val <<< (self.cursor.pos.val % 8 * 8)) % 2 ^ 64
            rw [BitVec.toNat_shiftLeft, hsh_val']
            have hcomm : 8 * (self.cursor.pos.val % 8) = (self.cursor.pos.val % 8) * 8 := Nat.mul_comm _ _
            rw [hcomm]; rfl
          · rw [List.getElem_set_ne (Ne.symm heq), ite_eq_right heq]
      rw [ha_sponge, lanes_padXor self.state self.cursor.pos.val (by omega) 31#u8]; rfl
    have ha1_sponge : a1 = padXor a 135 128#u8 := by
      apply Std.Array.ext
      apply List.ext_getElem
      · simp [a1, Std.Array.set, padXor, Array.from_val, a.property]
      · intro i hi1 hi2
        have h16v : (16#usize).val = 16 := rfl
        simp only [a1, Std.Array.set, padXor, Array.from_val, List.getElem_mapIdx, h16v]
        by_cases heq : i = 16
        · subst heq
          rw [List.getElem_set_self, ite_eq_left rfl]
          have hbit : ((1#u64).bv <<< 63 : BitVec 64) = BitVec.ofNat 64 ((128#u8).val <<< 56) := by decide
          exact congrArg (fun x : BitVec 64 => (⟨(a.val[16]'(by rw [a.property]; decide)).bv ^^^ x⟩ : Std.U64)) hbit
        · rw [List.getElem_set_ne (Ne.symm heq), ite_eq_right heq]
    rw [ha1_sponge, lanes_padXor a 135 (by decide) 128#u8, ha_eq]; rfl

private theorem ha_default_u64_25 :
    (Aeneas.Std.Mono.ha_default : Result (Array Std.U64 25#usize)) = ok (Array.repeat 25#usize 0#u64) := by
  unfold Aeneas.Std.Mono.ha_default Aeneas.Std.Mono.MonoDefault.default
    Aeneas.Std.Mono.instMonoDefaultArray
  simp [Aeneas.Std.Mono.MonoDefault.default]

private theorem with_f1600_eq (k : keccak.Keccak) (st : Array Std.U64 25#usize)
    (sc : sponge_cursor.SpongeCursor) (data : Slice Std.U8)
    (sc1 : sponge_cursor.SpongeCursor) (st1 : Array Std.U64 25#usize)
    (h : c.absorb_u64_le sc st c.keccak_p data = ok (sc1, st1)) :
    keccak.Keccak.with_f1600 c k (st, sc, data) = ok ((st1, sc, data), (st, sc1, data)) := by
  have h1 : keccak.Keccak.with_p1600.Closure.Insts.KeccakBackendsBackendClosure.call_once c (st, sc, data) =
      ok ((st1, sc, data), (st, sc1, data)) := by
    unfold keccak.Keccak.with_p1600.Closure.Insts.KeccakBackendsBackendClosure.call_once
      keccak.backends.soft.Backend.Insts.KeccakBackendsBackend.get_p1600
      shake.UpdateShake136.update.closure.Insts.CoreOpsFunctionFnOnceTupleArrowMut0ArrayU6425.call_once
    apply bind_step (rfl : ok c.keccak_p = ok _)
    apply bind_step (by apply bind_step h; rfl)
    rfl
  have h2 : keccak.Keccak.with_backend_1 c k (st, sc, data) = ok ((st1, sc, data), (st, sc1, data)) := by
    unfold keccak.Keccak.with_backend_1; apply bind_step h1; rfl
  have h3 : keccak.Keccak.with_p1600 c k (st, sc, data) = ok ((st1, sc, data), (st, sc1, data)) := by
    unfold keccak.Keccak.with_p1600; apply bind_step h2; rfl
  unfold keccak.Keccak.with_f1600; apply bind_step h3; rfl

private theorem with_f1600_1_eq (k : keccak.Keccak) (st : Array Std.U64 25#usize)
    (sc : sponge_cursor.SpongeCursor) (buf : Slice Std.U8)
    (sc1 : sponge_cursor.SpongeCursor) (st1 : Array Std.U64 25#usize)
    (out : Slice Std.U8)
    (h0 : c.squeeze_read_u64_le sc st c.keccak_p buf = ok (sc1, st1, out)) :
    keccak.Keccak.with_f1600_1 c k (st, sc, buf) =
      ok ((st1, sc, buf), (st, sc1, buf), (st, sc, out)) := by
  have h1 : keccak.Keccak.with_p1600.Closure_1.Insts.KeccakBackendsBackendClosure.call_once c (st, sc, buf) =
      ok ((st1, sc, buf), (st, sc1, buf), (st, sc, out)) := by
    unfold keccak.Keccak.with_p1600.Closure_1.Insts.KeccakBackendsBackendClosure.call_once
      keccak.backends.soft.Backend.Insts.KeccakBackendsBackend.get_p1600
      shake.XofReaderShakeReader136.read.closure.Insts.CoreOpsFunctionFnOnceTupleArrowMut0ArrayU6425.call_once
    apply bind_step (rfl : ok c.keccak_p = ok _)
    apply bind_step (by apply bind_step h0; rfl)
    rfl
  have h2 : keccak.Keccak.with_backend_2 c k (st, sc, buf) =
      ok ((st1, sc, buf), (st, sc1, buf), (st, sc, out)) := by
    unfold keccak.Keccak.with_backend_2; apply bind_step h1; rfl
  have h3 : keccak.Keccak.with_p1600_1 c k (st, sc, buf) =
      ok ((st1, sc, buf), (st, sc1, buf), (st, sc, out)) := by
    unfold keccak.Keccak.with_p1600_1; apply bind_step h2; rfl
  unfold keccak.Keccak.with_f1600_1; apply bind_step h3; rfl


def Shake256AbsorbingInv (acc : List UInt8) (sp : shake.Shake) : Prop :=
  (lanes sp.state, sp.cursor.pos.val) = absorb 136 acc ∧ sp.cursor.pos.val < 136

theorem shake256_default_spec :
    ∃ s, _root_.slh_dsa_gate_b.shake.Shake.Insts.CoreDefaultDefault.default = ok s ∧
      Shake256AbsorbingInv [] s := by
  refine ⟨{ state := Array.repeat 25#usize 0#u64, cursor := { pos := 0#u8 }, keccak := () }, ?_, ?_⟩
  · unfold _root_.slh_dsa_gate_b.shake.Shake.Insts.CoreDefaultDefault.default
      sponge_cursor.SpongeCursor.Insts.CoreDefaultDefault.default
      keccak.Keccak.new keccak.Keccak.Insts.CoreDefaultDefault.default
    rw [ha_default_u64_25]; simp only [bind_ok]
  · exact ⟨rfl, by decide⟩

theorem shake256_update_spec (laws : Shake256Correct c) {acc : List UInt8} {s : shake.Shake}
    (hinv : Shake256AbsorbingInv acc s) (data : Slice Std.U8) :
    ∃ s', shake.Shake.Insts.DigestUpdate.update c s data = ok s' ∧
      Shake256AbsorbingInv (acc ++ data.val.map u8ToByte) s' := by
  obtain ⟨cur', st', habs, heq, hp⟩ := laws.absorb c.keccak_p laws.permutation s.cursor s.state data hinv.2
  refine ⟨{ s with state := st', cursor := cur' }, ?_, ?_, hp⟩
  · unfold shake.Shake.Insts.DigestUpdate.update
    apply bind_step (with_f1600_eq c s.keccak s.state s.cursor data cur' st' habs)
    rfl
  · unfold absorb
    have ha := hinv.1
    unfold absorb at ha
    rw [List.foldl_append, ← ha]
    exact heq

theorem shake256_finalize_xof_into_spec (laws : Shake256Correct c) {input : List UInt8} {s : shake.Shake}
    (hinv : Shake256AbsorbingInv input s) (buf : Slice Std.U8) (hlen : buf.val.length < 136) :
    ∃ out : Slice Std.U8,
      digest.ExtendableOutput.finalize_xof_into.default c s buf = ok out ∧
      out.val.length = buf.val.length ∧
      out.val.map u8ToByte = shake256 input buf.val.length := by
  obtain ⟨s1, hpad, hspec⟩ := shake136_pad_refines s hinv.2
  obtain ⟨cur', st', out, hsq, hlen', hbytes⟩ :=
    laws.squeeze c.keccak_p laws.permutation s1.state buf hlen
  refine ⟨out, ?_, hlen', ?_⟩
  · unfold digest.ExtendableOutput.finalize_xof_into.default
      shake.Shake.Insts.DigestExtendableOutput.finalize_xof
      shake.ShakeReader.Insts.DigestXofReader.read
      sponge_cursor.SpongeCursor.Insts.CoreDefaultDefault.default
    apply bind_step (by apply bind_step hpad; apply bind_step (rfl : ok ({ pos := 0#u8 } : sponge_cursor.SpongeCursor) = ok _); rfl)
    apply bind_step (by apply bind_step (with_f1600_1_eq c s1.keccak s1.state { pos := 0#u8 } buf cur' st' out hsq); rfl)
    rfl
  · simp only [hbytes, hspec, shake256, sponge, shake256Rate, ← hinv.1]
    rfl

end SlhDsaGateB.Sponge
