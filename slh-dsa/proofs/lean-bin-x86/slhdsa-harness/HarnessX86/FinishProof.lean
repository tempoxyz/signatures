/-
Proof of sponge_finish_correct: the compiled slhdsa::shake256::Sponge::finish (pad the rate,
call permute, squeeze n output bytes, calling permute again at every 136-byte block boundary)
meets Spec.Keccak.finalize / Spec.Keccak.squeeze. Both call sites use permute_summary (the proof
of permute) as the callee contract via ReachesRet.call; nothing about permute is re-executed.
-/
import HarnessX86.Finish
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Janus Janus.Amd64 Janus.Amd64.Tactic
open Janus.Arm64.Memory
namespace HarnessX86

theorem testBit_readLE (m : Memory) : ∀ (n a i : Nat), i < 8 * n →
    (m.readLE a n).testBit i = (m.bytes (a + i / 8)).toNat.testBit (i % 8) := by
  intro n
  induction n with
  | zero => intro a i h; omega
  | succ n ih =>
    intro a i h
    have hb : (m.bytes a).toNat < 2 ^ 8 := (m.bytes a).isLt
    rw [readLE_succ, show (256 : Nat) = 2 ^ 8 from rfl, Nat.add_comm,
      Nat.testBit_two_pow_mul_add _ hb]
    by_cases hi : i < 8
    · rw [if_pos hi, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.add_zero]
    · rw [if_neg hi, ih (a + 1) (i - 8) (by omega), show a + 1 + (i - 8) / 8 = a + i / 8 by omega,
        show (i - 8) % 8 = i % 8 by omega]

theorem lane_bit (m : Memory) (P q i : Nat) (hq : q < 25) (hi : i < 64) :
    ((lanesAt m P)[q]!).getLsbD i = (m.bytes (P + 8 * q + i / 8)).getLsbD (i % 8) := by
  rw [lanesAt_get m P hq, BitVec.getLsbD_ofNat, testBit_readLE m 8 _ i (by omega)]
  simp only [hi, decide_true, Bool.true_and, BitVec.testBit_toNat]

theorem extractByte_lanesAt (m : Memory) (P pos : Nat) (hp : pos < 200) :
    Spec.Keccak.extractByte (lanesAt m P) pos = m.bytes (P + pos) := by
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  unfold Spec.Keccak.extractByte
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    lane_bit m P (pos / 8) _ (by omega) (by omega)]
  simp only [ht, decide_true, Bool.true_and]
  rw [show P + 8 * (pos / 8) + (8 * (pos % 8) + t) / 8 = P + pos by omega,
    show (8 * (pos % 8) + t) % 8 = t by omega]

theorem getElem!_setIfInBounds' (a : Array (BitVec 64)) (h : a.size = 25) (q k : Nat) (hq : q < 25)
    (hk : k < 25) (v : BitVec 64) :
    (a.setIfInBounds q v)[k]! = if q = k then v else a[k]! := by
  rw [getElem!_pos _ _ (by simp [h, hk]), Array.getElem_setIfInBounds, getElem!_pos _ _ (by omega)]

theorem xorByte_size (a : Spec.Keccak.State) (pos : Nat) (b : BitVec 8) :
    (Spec.Keccak.xorByte a pos b).size = a.size := by
  simp [Spec.Keccak.xorByte]

theorem lanesAt_xorByte (m : Memory) (P pos : Nat) (hp : pos < 200) (b : BitVec 8) :
    lanesAt (m.writeLE (P + pos) 1 (m.bytes (P + pos) ^^^ b).toNat) P =
      Spec.Keccak.xorByte (lanesAt m P) pos b := by
  apply arr_eq (lanesAt_size _ _) (by rw [xorByte_size, lanesAt_size])
  intro k hk
  unfold Spec.Keccak.xorByte
  rw [getElem!_setIfInBounds' _ (lanesAt_size _ _) _ _ (by omega) hk]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [lane_bit _ P k i hk hi, bytes_writeLE]
  by_cases hk' : pos / 8 = k
  · subst hk'
    rw [if_pos rfl, BitVec.getLsbD_xor, lane_bit m P _ i hk hi, BitVec.getLsbD_shiftLeft,
      BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
    by_cases hin : P + pos ≤ P + 8 * (pos / 8) + i / 8 ∧ P + 8 * (pos / 8) + i / 8 < P + pos + 1
    · rw [if_pos hin, show P + 8 * (pos / 8) + i / 8 - (P + pos) = 0 by omega, Nat.pow_zero,
        Nat.div_one, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.getLsbD_xor,
        show P + 8 * (pos / 8) + i / 8 = P + pos by omega]
      have h1 : ¬ i < 8 * (pos % 8) := by omega
      have h2 : i - 8 * (pos % 8) < 8 := by omega
      simp only [hi, h1, h2, decide_true, decide_false, Bool.not_false, Bool.true_and]
      rw [show i - 8 * (pos % 8) = i % 8 by omega]
      have h6 : i % 8 < 64 := by omega
      simp [h6]
    · rw [if_neg hin]
      have h3 : i < 8 * (pos % 8) ∨ 8 ≤ i - 8 * (pos % 8) := by omega
      rcases h3 with h3 | h3
      · simp [h3]
      · have h4 : ¬ i < 8 * (pos % 8) := by omega
        have h5 : ¬ i - 8 * (pos % 8) < 8 := by omega
        rw [BitVec.getLsbD_of_ge b _ (by omega)]
        simp
  · rw [if_neg hk', lane_bit m P k i hk hi, if_neg (by omega)]

theorem lanesAt_write8 (m : Memory) (P q v : Nat) (hq : q < 25) :
    lanesAt (m.writeLE (P + 8 * q) 8 v) P = (lanesAt m P).setIfInBounds q (BitVec.ofNat 64 v) := by
  apply arr_eq (lanesAt_size _ _) (by simp [lanesAt_size])
  intro k hk
  rw [getElem!_setIfInBounds' _ (lanesAt_size _ _) _ _ hq hk, lanesAt_get _ _ hk]
  by_cases h : q = k
  · subst h
    rw [if_pos rfl, readLE_writeLE_same _ _ _ rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  · rw [if_neg h, readLE_writeLE_disjoint _ _ (by omega), lanesAt_get _ _ hk]

theorem lanesAt_write_apart (m : Memory) (P a n v : Nat) (h : a + n ≤ P ∨ P + 200 ≤ a) :
    lanesAt (m.writeLE a n v) P = lanesAt m P := by
  apply arr_eq (lanesAt_size _ _) (lanesAt_size _ _)
  intro k hk
  rw [lanesAt_get _ _ hk, lanesAt_get _ _ hk, readLE_writeLE_disjoint _ _ (by omega)]

theorem lanesAt_frame {m m' : Memory} {rs : List (Nat × Nat)} (h : MemFrame m m' rs) (P : Nat)
    (ho : ∀ k, k < 25 → Outside (P + 8 * k) 8 rs) : lanesAt m' P = lanesAt m P := by
  apply arr_eq (lanesAt_size _ _) (lanesAt_size _ _)
  intro k hk
  rw [lanesAt_get _ _ hk, lanesAt_get _ _ hk, h.readLE _ _ (ho k hk)]


theorem outBytes_succ (m : Memory) (a j : Nat) :
    outBytes m a (j + 1) = outBytes m a j ++ [m.bytes (a + j)] := by
  simp [outBytes, List.range_succ]

theorem outBytes_congr {m m' : Memory} {a j : Nat} (h : ∀ i, i < j → m'.bytes (a + i) = m.bytes (a + i)) :
    outBytes m' a j = outBytes m a j := by
  unfold outBytes
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

abbrev finHead : Nat := 0x21a9ac

/-- What finish guarantees about the output (relative to the squeezed state A). -/
def FinOut (s : State) (A : Spec.Keccak.State) (s' : State) : Prop :=
  outBytes s'.mem (s.regs 6).toNat (s.regs 2).toNat = Spec.Keccak.squeeze A 0 (s.regs 2).toNat ∧
  s'.regs 4 = s.regs 4 + 8 ∧
  s'.regs 3 = s.regs 3 ∧ s'.regs 5 = s.regs 5 ∧ s'.regs 12 = s.regs 12 ∧
  s'.regs 13 = s.regs 13 ∧ s'.regs 14 = s.regs 14 ∧ s'.regs 15 = s.regs 15 ∧
  MemFrame s.mem s'.mem [((s.regs 4).toNat - 288, (s.regs 4).toNat),
    ((s.regs 7).toNat, (s.regs 7).toNat + 200),
    ((s.regs 6).toNat, (s.regs 6).toNat + (s.regs 2).toNat)] ∧
  program.DataLoaded s'.mem


theorem outBytes_write_byte (m : Memory) (O j b : Nat) :
    outBytes (m.writeLE (O + j) 1 b) O (j + 1) = outBytes m O j ++ [BitVec.ofNat 8 b] := by
  rw [outBytes_succ, outBytes_congr (m := m) (fun i hi => bytes_writeLE_outside _ (by omega)),
    bytes_writeLE_inside _ (by omega) (by omega)]
  simp

theorem memFrame_writeLE' (m : Memory) (a k v : Nat) : MemFrame m (m.writeLE a k v) [(a, a + k)] :=
  ⟨fun b n ho => by
    simp only [outside_cons, outside_nil, and_true] at ho
    exact readLE_writeLE_disjoint _ _ (by omega), fun _ _ _ => by simp⟩

/-- The loop state shared by the loop head and the byte copy: the step counters, the
registers finish keeps (n, out, the sponge pointer, rsp), the callee-saved registers it has
not touched, its four saved registers and the return address on the stack, the memory frame
against the entry memory, and the round-constant table. -/
def Common (s S : State) (j d pos : Nat) : Prop :=
  j + d + 1 = (s.regs 2).toNat ∧
  S.regs 0 = BitVec.ofNat 64 pos ∧ S.regs 12 = BitVec.ofNat 64 j ∧
  S.regs 3 = s.regs 2 ∧ S.regs 14 = s.regs 6 ∧ S.regs 15 = s.regs 7 ∧
  S.regs 4 = s.regs 4 - 40#64 ∧ S.regs 5 = s.regs 5 ∧ S.regs 13 = s.regs 13 ∧
  S.mem.readLE ((s.regs 4).toNat - 8) 8 = (s.regs 15).toNat ∧
  S.mem.readLE ((s.regs 4).toNat - 16) 8 = (s.regs 14).toNat ∧
  S.mem.readLE ((s.regs 4).toNat - 24) 8 = (s.regs 12).toNat ∧
  S.mem.readLE ((s.regs 4).toNat - 32) 8 = (s.regs 3).toNat ∧
  S.mem.readLE (s.regs 4).toNat 8 = s.mem.readLE (s.regs 4).toNat 8 ∧
  MemFrame s.mem S.mem [((s.regs 4).toNat - 288, (s.regs 4).toNat),
      ((s.regs 7).toNat, (s.regs 7).toNat + 200),
      ((s.regs 6).toNat, (s.regs 6).toNat + (s.regs 2).toNat)] ∧
  program.DataLoaded S.mem

/-- The loop invariant at the head: the j bytes written so far followed by the rest of the
squeeze from the current lanes and position give the whole squeeze of A. -/
def HeadInv (s : State) (A : Spec.Keccak.State) (S : State) (j d pos : Nat) : Prop :=
  S.rip = BitVec.ofNat 64 finHead ∧ Common s S j d pos ∧ pos ≤ 136 ∧
  outBytes S.mem (s.regs 6).toNat j ++
      Spec.Keccak.squeeze (lanesAt S.mem (s.regs 7).toNat) pos (d + 1) =
    Spec.Keccak.squeeze A 0 (s.regs 2).toNat

theorem copy_step (s : State) (hpre : FinPre s) (A : Spec.Keccak.State) (d j pos : Nat) (T : State)
    (hpc : T.rip = BitVec.ofNat 64 0x21a98a) (hc : Common s T j d pos) (hp : pos < 136)
    (heq : outBytes T.mem (s.regs 6).toNat j ++
      (Spec.Keccak.extractByte (lanesAt T.mem (s.regs 7).toNat) pos ::
        Spec.Keccak.squeeze (lanesAt T.mem (s.regs 7).toNat) (pos + 1) d) =
      Spec.Keccak.squeeze A 0 (s.regs 2).toNat)
    (hnext : ∀ d', d = d' + 1 → ∀ S p', HeadInv s A S (j + 1) d' p' →
      ReachesRet program (retAddrOf s) S (FinOut s A)) :
    ReachesRet program (retAddrOf s) T (FinOut s A) := by
  obtain ⟨hr, h288, hsp, hfr, hP, hPa, hpa, hpos', hO, hOa, d1, d2, d3, hdl0⟩ := hpre
  obtain ⟨hn, h0, h12, h3, h14, h15, h4, h5, h13, m8, m16, m24, m32, mret, hF, hdl⟩ := hc
  have hfrS : T.mem.accessible ((s.regs 4).toNat - 288) 296 true = true := by rw [hF.accessible]; exact hfr
  have hPaS : T.mem.accessible (s.regs 7).toNat 200 true = true := by rw [hF.accessible]; exact hPa
  have hOaS : T.mem.accessible (s.regs 6).toNat (s.regs 2).toNat true = true := by rw [hF.accessible]; exact hOa
  have hand := and_m8 pos (by omega)
  have haddr : pos % 8 + ((pos &&& 18446744073709551608) + (s.regs 7).toNat) = (s.regs 7).toNat + pos := by
    omega
  have hjb : (s.regs 6).toNat + j + 1 ≤ (s.regs 6).toNat + (s.regs 2).toNat := by omega
  have hwF : MemFrame s.mem (T.mem.writeLE ((s.regs 6).toNat + j) 1
      (T.mem.readLE ((s.regs 7).toNat + pos) 1)) [((s.regs 4).toNat - 288, (s.regs 4).toNat),
      ((s.regs 7).toNat, (s.regs 7).toNat + 200),
      ((s.regs 6).toNat, (s.regs 6).toNat + (s.regs 2).toNat)] :=
    MemFrame.trans hF (memFrame_writeLE' _ _ _ _) (fun a k ho => by
      refine ⟨ho, ?_⟩
      simp only [outside_cons, outside_nil, and_true] at ho ⊢
      omega)
  have hwD : program.DataLoaded (T.mem.writeLE ((s.regs 6).toNat + j) 1
      (T.mem.readLE ((s.regs 7).toNat + pos) 1)) :=
    dataLoaded_writeLE hdl (accessible_sub _ hOaS (Or.inr rfl) (by omega) hjb)
  janus64_run until [0x21a9ac]
  all_goals (rw [haddr] at *)
  · -- returned: the last byte
    have e : (s.regs 2).toNat = j + 1 := by omega
    have hd : d = 0 := by omega
    subst hd
    refine ⟨?_, by simp [setRegF], by simp [setRegF], by simp [setRegF, h5], by simp [setRegF],
      by simp [setRegF, h13], by simp [setRegF], by simp [setRegF], hwF, hwD⟩
    rw [← heq]
    simp only []
    rw [e, outBytes_write_byte, ofNat_readLE_one, extractByte_lanesAt _ _ _ (by omega)]
    rfl
  · -- back at the head
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    refine hnext d' rfl _ (pos + 1) ⟨rfl, ⟨by omega, by simp [setRegF], by simp [setRegF], by simp [setRegF, h3],
      by simp [setRegF, h14], by simp [setRegF, h15], by simp [setRegF, h4], by simp [setRegF, h5],
      by simp [setRegF, h13], ?_, ?_, ?_, ?_, ?_, hwF, hwD⟩, by omega, ?_⟩
    · simp only []; rw [readLE_writeLE_disjoint _ _ (by omega)]; exact m8
    · simp only []; rw [readLE_writeLE_disjoint _ _ (by omega)]; exact m16
    · simp only []; rw [readLE_writeLE_disjoint _ _ (by omega)]; exact m24
    · simp only []; rw [readLE_writeLE_disjoint _ _ (by omega)]; exact m32
    · simp only []; rw [readLE_writeLE_disjoint _ _ (by omega)]; exact mret
    · simp only []
      rw [lanesAt_write_apart _ _ _ _ _ (by omega), outBytes_write_byte, ofNat_readLE_one,
        ← extractByte_lanesAt _ _ _ (by omega), List.append_assoc, List.singleton_append]
      exact heq

theorem bytes_of_frame {m m' : Memory} {rs : List (Nat × Nat)} (h : MemFrame m m' rs) {a : Nat}
    (ho : Outside a 1 rs) : m'.bytes a = m.bytes a := by
  have := h.readLE a 1 ho
  simp only [readLE_one] at this
  exact BitVec.eq_of_toNat_eq this

theorem sub48_add8 (x : BitVec 64) (h : 288 ≤ x.toNat) : x - 48#64 + 8#64 = x - 40#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem toNat_sub48 (x : BitVec 64) (h : 288 ≤ x.toNat) : (x - 48#64).toNat = x.toNat - 48 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem head_step (s : State) (hpre : FinPre s) (A : Spec.Keccak.State) (d j pos : Nat) (S : State)
    (hI : HeadInv s A S j d pos)
    (hnext : ∀ d', d = d' + 1 → ∀ S p', HeadInv s A S (j + 1) d' p' →
      ReachesRet program (retAddrOf s) S (FinOut s A)) :
    ReachesRet program (retAddrOf s) S (FinOut s A) := by
  have hpre' := hpre
  obtain ⟨hr, h288, hsp, hfr, hP, hPa, hpa, hpos', hO, hOa, d1, d2, d3, hdl0⟩ := hpre'
  obtain ⟨hpc, hc, hp, heq⟩ := hI
  have hc' := hc
  obtain ⟨hn, h0, h12, h3, h14, h15, h4, h5, h13, m8, m16, m24, m32, mret, hF, hdl⟩ := hc'
  have hfrS : S.mem.accessible ((s.regs 4).toNat - 288) 296 true = true := by rw [hF.accessible]; exact hfr
  have hPaS : S.mem.accessible (s.regs 7).toNat 200 true = true := by rw [hF.accessible]; exact hPa
  by_cases h136 : pos = 136
  · subst h136
    have hR48 : (s.regs 4 - 48#64).toNat = (s.regs 4).toNat - 48 := toNat_sub48 _ h288
    have hwD : program.DataLoaded (S.mem.writeLE ((s.regs 4).toNat - 48) 8 2206088) :=
      dataLoaded_writeLE hdl (accessible_sub _ hfrS (Or.inr rfl) (by omega) (by omega))
    janus64_run until [0x21a3c0]
    refine ReachesRet.call permute_summary (by rfl) ?_ (fun s' hr hpost => ?_)
    · have hm : (18446744073709551568 + (s.regs 4).toNat) % 18446744073709551616 = (s.regs 4).toNat - 48 := by
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hwD⟩ <;> simp only [setRegF] <;> simp only [BitVec.toNat_sub,
        BitVec.toNat_ofNat, if_pos, if_neg, ite_true, ite_false] <;> simp <;> (try rw [hm])
      all_goals (try rw [readLE_writeLE_self])
      · decide
      · right; decide
      · omega
      · exact accessible_sub _ hfrS (Or.inr rfl) (by omega) (by omega)
      · exact hPaS
      · omega
    · obtain ⟨hL, hs4, hs3, hs5, hs12, hs13, hs14, hs15, hpF, hpD⟩ := hpost
      simp [setRegF] at hL hs4 hs3 hs5 hs12 hs13 hs14 hs15 hpF
      have hm : (18446744073709551568 + (s.regs 4).toNat) % 18446744073709551616 = (s.regs 4).toNat - 48 := by
        omega
      rw [hm] at hpF
      rw [lanesAt_write_apart _ _ _ _ _ (by omega)] at hL
      have hpc' : s'.rip = BitVec.ofNat 64 0x21a988 := by
        rw [hr, retAddrOf_eq]
        simp [setRegF, hR48, readLE_writeLE_self]
      have hs4' : s'.regs 4 = s.regs 4 - 40#64 := by rw [hs4]; exact sub48_add8 _ h288
      have hW : MemFrame S.mem s'.mem [((s.regs 4).toNat - 288, (s.regs 4).toNat),
          ((s.regs 7).toNat, (s.regs 7).toNat + 200)] :=
        MemFrame.trans (memFrame_writeLE' _ _ _ _) hpF (fun a k ho => by
          simp only [outside_cons, outside_nil, and_true] at ho ⊢
          omega)
      have hF' : MemFrame s.mem s'.mem [((s.regs 4).toNat - 288, (s.regs 4).toNat),
          ((s.regs 7).toNat, (s.regs 7).toNat + 200),
          ((s.regs 6).toNat, (s.regs 6).toNat + (s.regs 2).toNat)] :=
        MemFrame.trans hF hW (fun a k ho => by
          refine ⟨ho, ?_⟩
          simp only [outside_cons, outside_nil, and_true] at ho ⊢
          omega)
      have hslot : ∀ a, (s.regs 4).toNat - 40 ≤ a → a + 8 ≤ (s.regs 4).toNat + 8 →
          s'.mem.readLE a 8 = S.mem.readLE a 8 := by
        intro a h1 h2
        rw [hpF.readLE _ _ (by simp only [outside_cons, outside_nil, and_true]; omega),
          readLE_writeLE_disjoint _ _ (by omega)]
      janus64_run until [0x21a98a]
      refine copy_step s hpre A d j 0 _ rfl ⟨hn, by simp [setRegF], by simp [setRegF, hs12, h12],
        by simp [setRegF, hs3, h3], by simp [setRegF, hs14, h14], by simp [setRegF, hs15, h15],
        by simp [setRegF, hs4'], by simp [setRegF, hs5, h5], by simp [setRegF, hs13, h13],
        ?_, ?_, ?_, ?_, ?_, hF', hpD⟩ (by omega) ?_ hnext
      · simp only []; rw [hslot _ (by omega) (by omega)]; exact m8
      · simp only []; rw [hslot _ (by omega) (by omega)]; exact m16
      · simp only []; rw [hslot _ (by omega) (by omega)]; exact m24
      · simp only []; rw [hslot _ (by omega) (by omega)]; exact m32
      · simp only []; rw [hslot _ (by omega) (by omega)]; exact mret
      · simp only []
        rw [← heq, hL, outBytes_congr (m := S.mem) (fun i hi => bytes_of_frame hW (by
          simp only [outside_cons, outside_nil, and_true]; omega))]
        rfl
  · janus64_run until [0x21a98a]
    refine copy_step s hpre A d j pos _ rfl hc (by omega) ?_ hnext
    rw [← heq]
    simp only [Spec.Keccak.squeeze, if_neg h136]

theorem head_loop (s : State) (hpre : FinPre s) (A : Spec.Keccak.State) :
    ∀ d j pos S, HeadInv s A S j d pos → ReachesRet program (retAddrOf s) S (FinOut s A) := by
  intro d
  induction d with
  | zero =>
    intro j pos S hI
    exact head_step s hpre A 0 j pos S hI (fun d' h => by omega)
  | succ d ih =>
    intro j pos S hI
    exact head_step s hpre A (d + 1) j pos S hI (fun d' h S' p' hI' => by
      obtain rfl : d = d' := by omega
      exact ih (j + 1) p' S' hI')

theorem memFrame_write_in {m m' : Memory} {rs : List (Nat × Nat)} (h : MemFrame m m' rs) (a k v : Nat)
    (hs : ∀ b n, Outside b n rs → b + n ≤ a ∨ a + k ≤ b) : MemFrame m (m'.writeLE a k v) rs :=
  MemFrame.trans h (memFrame_writeLE' _ _ _ _) (fun b n ho => ⟨ho, by
    simp only [outside_cons, outside_nil, and_true]; exact hs b n ho⟩)

theorem readLE_self8 (m : Memory) (a : Nat) (x : BitVec 64) : (m.writeLE a 8 x.toNat).readLE a 8 = x.toNat := by
  rw [readLE_writeLE_self]
  exact Nat.mod_eq_of_lt x.isLt

theorem shift_eq (x : Nat) : (31#64 <<< (x * 8 % 64)) = (0x1f#8).zeroExtend 64 <<< (8 * (x % 8)) := by
  have h : x * 8 % 64 = 8 * (x % 8) := by omega
  rw [h]
  rfl

theorem after_call (s : State) (hpre : FinPre s) (Sc : State) (V : BitVec 64) (M6 : Memory)
    (hV : V = (0x1f#8).zeroExtend 64 <<< (8 * (s.mem.readLE ((s.regs 7).toNat + 200) 8 % 8)))
    (hpc : Sc.rip = BitVec.ofNat 64 0x21a3c0)
    (hr3 : Sc.regs 3 = s.regs 2) (hr4 : Sc.regs 4 = s.regs 4 - 48#64) (hr5 : Sc.regs 5 = s.regs 5)
    (hr7 : Sc.regs 7 = s.regs 7) (hr12 : Sc.regs 12 = s.regs 12) (hr13 : Sc.regs 13 = s.regs 13)
    (hr14 : Sc.regs 14 = s.regs 6) (hr15 : Sc.regs 15 = s.regs 7)
    (hM6 : M6 = (((((s.mem.writeLE ((s.regs 4).toNat - 8) 8 (s.regs 15).toNat).writeLE
        ((s.regs 4).toNat - 16) 8 (s.regs 14).toNat).writeLE ((s.regs 4).toNat - 24) 8 (s.regs 12).toNat).writeLE
        ((s.regs 4).toNat - 32) 8 (s.regs 3).toNat).writeLE ((s.regs 4).toNat - 40) 8 (s.regs 0).toNat).writeLE
        ((s.regs 7).toNat + (s.mem.readLE ((s.regs 7).toNat + 200) 8 &&& 18446744073709551608)) 8
        (BitVec.ofNat 64 (s.mem.readLE ((s.regs 7).toNat +
          (s.mem.readLE ((s.regs 7).toNat + 200) 8 &&& 18446744073709551608)) 8) ^^^ V).toNat)
    (hmem : Sc.mem = (M6.writeLE ((s.regs 7).toNat + 135) 1
        (BitVec.ofNat 8 (M6.readLE ((s.regs 7).toNat + 135) 1) ^^^ 128#8).toNat).writeLE
        ((s.regs 4).toNat - 48) 8 2206067) :
    ReachesRet program (retAddrOf s) Sc (FinOut s (Spec.Keccak.finalize (lanesAt s.mem (s.regs 7).toNat,
      s.mem.readLE ((s.regs 7).toNat + 200) 8))) := by
  have hpre' := hpre
  obtain ⟨hr, h288, hsp, hfr, hP, hPa, hpa, hpos', hO, hOa, d1, d2, d3, hdl0⟩ := hpre'
  have hand := and_m8 _ hpos'
  have hR48 : (s.regs 4 - 48#64).toNat = (s.regs 4).toNat - 48 := toNat_sub48 _ h288
  have hF6 : MemFrame s.mem M6 [((s.regs 4).toNat - 288, (s.regs 4).toNat),
      ((s.regs 7).toNat, (s.regs 7).toNat + 200),
      ((s.regs 6).toNat, (s.regs 6).toNat + (s.regs 2).toNat)] := by
    rw [hM6, hand]
    refine memFrame_write_in (memFrame_write_in (memFrame_write_in (memFrame_write_in
      (memFrame_write_in (memFrame_write_in ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩ _ _ _ ?_)
      _ _ _ ?_) _ _ _ ?_) _ _ _ ?_) _ _ _ ?_) _ _ _ ?_ <;>
      (intro b n ho; simp only [outside_cons, outside_nil, and_true] at ho; omega)
  have hFc : MemFrame s.mem Sc.mem [((s.regs 4).toNat - 288, (s.regs 4).toNat),
      ((s.regs 7).toNat, (s.regs 7).toNat + 200),
      ((s.regs 6).toNat, (s.regs 6).toNat + (s.regs 2).toNat)] := by
    rw [hmem]
    refine memFrame_write_in (memFrame_write_in hF6 _ _ _ ?_) _ _ _ ?_ <;>
      (intro b n ho; simp only [outside_cons, outside_nil, and_true] at ho; omega)
  have hdlc : program.DataLoaded Sc.mem := by
    rw [hmem, hM6, hand]
    refine dataLoaded_writeLE (dataLoaded_writeLE (dataLoaded_writeLE (dataLoaded_writeLE
      (dataLoaded_writeLE (dataLoaded_writeLE (dataLoaded_writeLE (dataLoaded_writeLE hdl0 ?_) ?_) ?_) ?_)
      ?_) ?_) ?_) ?_ <;> (try simp only [accessible_writeLE]) <;>
      first
        | exact accessible_sub _ hfr (Or.inr rfl) (by omega) (by omega)
        | exact accessible_sub _ hPa (Or.inr rfl) (by omega) (by omega)
  have hL : lanesAt Sc.mem (s.regs 7).toNat = Spec.Keccak.xorByte (Spec.Keccak.xorByte
      (lanesAt s.mem (s.regs 7).toNat) (s.mem.readLE ((s.regs 7).toNat + 200) 8) 0x1f) 135 0x80 := by
    have h6 : lanesAt M6 (s.regs 7).toNat = Spec.Keccak.xorByte
        (lanesAt s.mem (s.regs 7).toNat) (s.mem.readLE ((s.regs 7).toNat + 200) 8) 0x1f := by
      rw [hM6, hand, lanesAt_write8 _ _ _ _ (by omega)]
      rw [lanesAt_write_apart _ _ _ _ _ (by omega), lanesAt_write_apart _ _ _ _ _ (by omega),
        lanesAt_write_apart _ _ _ _ _ (by omega), lanesAt_write_apart _ _ _ _ _ (by omega),
        lanesAt_write_apart _ _ _ _ _ (by omega)]
      unfold Spec.Keccak.xorByte
      rw [lanesAt_get _ _ (by omega), hV, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rfl
    rw [hmem, lanesAt_write_apart _ _ _ _ _ (by omega), ofNat_readLE_one, lanesAt_xorByte _ _ _ (by omega), h6]
    rfl
  have hsl : ∀ a k, k ≤ 8 → ((s.regs 4).toNat - 32 ≤ a) → a + k ≤ (s.regs 4).toNat + 8 →
      Sc.mem.readLE a k = (s.mem.writeLE ((s.regs 4).toNat - 8) 8 (s.regs 15).toNat |>.writeLE
        ((s.regs 4).toNat - 16) 8 (s.regs 14).toNat |>.writeLE ((s.regs 4).toNat - 24) 8 (s.regs 12).toNat
        |>.writeLE ((s.regs 4).toNat - 32) 8 (s.regs 3).toNat).readLE a k := by
    intro a k hk h1 h2
    conv => lhs; rw [hmem, readLE_writeLE_disjoint _ _ (by omega), readLE_writeLE_disjoint _ _ (by omega), hM6, hand, readLE_writeLE_disjoint _ _ (by omega), readLE_writeLE_disjoint _ _ (by omega)]
  have m8 : Sc.mem.readLE ((s.regs 4).toNat - 8) 8 = (s.regs 15).toNat := by
    rw [hsl _ _ (by omega) (by omega) (by omega), readLE_writeLE_disjoint _ _ (by omega),
      readLE_writeLE_disjoint _ _ (by omega), readLE_writeLE_disjoint _ _ (by omega), readLE_self8]
  have m16 : Sc.mem.readLE ((s.regs 4).toNat - 16) 8 = (s.regs 14).toNat := by
    rw [hsl _ _ (by omega) (by omega) (by omega), readLE_writeLE_disjoint _ _ (by omega),
      readLE_writeLE_disjoint _ _ (by omega), readLE_self8]
  have m24 : Sc.mem.readLE ((s.regs 4).toNat - 24) 8 = (s.regs 12).toNat := by
    rw [hsl _ _ (by omega) (by omega) (by omega), readLE_writeLE_disjoint _ _ (by omega), readLE_self8]
  have m32 : Sc.mem.readLE ((s.regs 4).toNat - 32) 8 = (s.regs 3).toNat := by
    rw [hsl _ _ (by omega) (by omega) (by omega), readLE_self8]
  have mret : Sc.mem.readLE (s.regs 4).toNat 8 = s.mem.readLE (s.regs 4).toNat 8 := by
    rw [hsl _ _ (by omega) (by omega) (by omega), readLE_writeLE_disjoint _ _ (by omega),
      readLE_writeLE_disjoint _ _ (by omega), readLE_writeLE_disjoint _ _ (by omega),
      readLE_writeLE_disjoint _ _ (by omega)]
  have mcall : Sc.mem.readLE ((s.regs 4).toNat - 48) 8 = 2206067 := by
    rw [hmem, readLE_writeLE_self]
  refine ReachesRet.call permute_summary (by rw [hpc]; rfl) ⟨?_, ?_, ?_, ?_, ?_, ?_, hdlc⟩
    (fun s' hr' hpost => ?_)
  · rw [hr4, hR48, mcall]; decide
  · rw [hr4, hR48, mcall]; right; decide
  · rw [hr4, hR48]; omega
  · rw [hr4, hR48, hFc.accessible]; exact accessible_sub _ hfr (Or.inr rfl) (by omega) (by omega)
  · rw [hr7, hFc.accessible]; exact hPa
  · rw [hr4, hR48, hr7]; omega
  · obtain ⟨hL', hs4, hs3, hs5, hs12, hs13, hs14, hs15, hpF, hpD⟩ := hpost
    rw [hr4, hR48, hr7] at hpF
    rw [hr7, hL] at hL'
    rw [hr4] at hs4
    rw [hr3] at hs3
    rw [hr5] at hs5
    rw [hr12] at hs12
    rw [hr13] at hs13
    rw [hr14] at hs14
    rw [hr15] at hs15
    have hpc' : s'.rip = BitVec.ofNat 64 0x21a973 := by rw [hr', retAddrOf_eq, hr4, hR48, mcall]
    have hs4' : s'.regs 4 = s.regs 4 - 40#64 := by rw [hs4]; exact sub48_add8 _ h288
    have hF' : MemFrame s.mem s'.mem [((s.regs 4).toNat - 288, (s.regs 4).toNat),
        ((s.regs 7).toNat, (s.regs 7).toNat + 200),
        ((s.regs 6).toNat, (s.regs 6).toNat + (s.regs 2).toNat)] :=
      MemFrame.trans hFc hpF (fun a k ho => by
        refine ⟨ho, ?_⟩
        simp only [outside_cons, outside_nil, and_true] at ho ⊢
        omega)
    have hpS : ∀ a, (s.regs 4).toNat - 32 ≤ a → a + 8 ≤ (s.regs 4).toNat + 8 →
        s'.mem.readLE a 8 = Sc.mem.readLE a 8 := fun a h1 h2 =>
      hpF.readLE _ _ (by simp only [outside_cons, outside_nil, and_true]; omega)
    have m8' : s'.mem.readLE ((s.regs 4).toNat - 8) 8 = (s.regs 15).toNat := by
      rw [hpS _ (by omega) (by omega)]; exact m8
    have m16' : s'.mem.readLE ((s.regs 4).toNat - 16) 8 = (s.regs 14).toNat := by
      rw [hpS _ (by omega) (by omega)]; exact m16
    have m24' : s'.mem.readLE ((s.regs 4).toNat - 24) 8 = (s.regs 12).toNat := by
      rw [hpS _ (by omega) (by omega)]; exact m24
    have m32' : s'.mem.readLE ((s.regs 4).toNat - 32) 8 = (s.regs 3).toNat := by
      rw [hpS _ (by omega) (by omega)]; exact m32
    have mret' : s'.mem.readLE (s.regs 4).toNat 8 = s.mem.readLE (s.regs 4).toNat 8 := by
      rw [hpS _ (by omega) (by omega)]; exact mret
    have hfrS : s'.mem.accessible ((s.regs 4).toNat - 288) 296 true = true := by rw [hF'.accessible]; exact hfr
    clear hpS hFc hpF hsl m8 m16 m24 m32 mret mcall hdlc hL hF6 hmem hM6 hr' hpc
    janus64_run until [0x21a9ac]
    · have hn0 : (s.regs 2).toNat = 0 := by assumption
      refine ⟨?_, by simp [setRegF], by simp [setRegF], by simp [setRegF, hs5], by simp [setRegF],
        by simp [setRegF, hs13], by simp [setRegF], by simp [setRegF], hF', hpD⟩
      simp only []
      rw [hn0]
      rfl
    · refine head_loop s hpre _ ((s.regs 2).toNat - 1) 0 0 _ ⟨rfl, ⟨by omega, by simp [setRegF],
        by simp [setRegF], by simp [setRegF, hs3], by simp [setRegF, hs14], by simp [setRegF, hs15],
        by simp [setRegF, hs4'], by simp [setRegF, hs5], by simp [setRegF, hs13], m8', m16', m24', m32',
        mret', hF', hpD⟩, by omega, ?_⟩
      simp only []
      rw [hL', show (s.regs 2).toNat - 1 + 1 = (s.regs 2).toNat by omega]
      rfl

theorem sponge_finish_correct : Summary program finishBase FinPre (fun s s' =>
    FinOut s (Spec.Keccak.finalize (lanesAt s.mem (s.regs 7).toNat,
      s.mem.readLE ((s.regs 7).toNat + 200) 8)) s') := by
  intro s hpc hpre
  have hpre' := hpre
  obtain ⟨hr, h288, hsp, hfr, hP, hPa, hpa, hpos', hO, hOa, d1, d2, d3, hdl0⟩ := hpre'
  unfold finishBase at hpc
  have hand := and_m8 _ hpos'
  janus64_run until [0x21a3c0, 0x21a9bc]
  · refine after_call s hpre _ _ _ ?_ rfl (by simp [setRegF]) (by simp [setRegF]) (by simp [setRegF])
      (by simp [setRegF]) (by simp [setRegF]) (by simp [setRegF]) (by simp [setRegF]) (by simp [setRegF]) rfl rfl
    rw [← shift_eq, hbr]
    simp
  · refine after_call s hpre _ _ _ ?_ rfl (by simp [setRegF]) (by simp [setRegF]) (by simp [setRegF])
      (by simp [setRegF]) (by simp [setRegF]) (by simp [setRegF]) (by simp [setRegF]) (by simp [setRegF]) rfl rfl
    exact shift_eq _

/-- End to end: if the sponge state at RDI is SHAKE256 having absorbed msg, then the n bytes
written at RSI are exactly SHAKE256(msg, n). -/
theorem sponge_finish_shake256 (msg : Spec.Bytes) : Summary program finishBase
    (fun s => FinPre s ∧ (lanesAt s.mem (s.regs 7).toNat,
      s.mem.readLE ((s.regs 7).toNat + 200) 8) = msg.foldl Spec.Keccak.feed Spec.Keccak.initial)
    (fun s s' => outBytes s'.mem (s.regs 6).toNat (s.regs 2).toNat =
      Spec.shake256 msg (s.regs 2).toNat) := by
  intro s hpc hh
  obtain ⟨hpre, hst⟩ := hh
  refine (sponge_finish_correct s hpc hpre).mono ?_
  intro s' h
  simp only at h ⊢
  rw [h.1, hst]
  rfl

end HarnessX86
