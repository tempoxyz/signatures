import RpqBinary.CompressParts
import RpqBinary.SpecLemmas
/-!
# Headline: the machine code of \`rpq_compress_portable\` computes \`Spec.SHA256.compress\`

Composition of the prologue, the \`schedule\` call, the state loads, the 64-round
loop and the epilogue: 3176 instructions from the entry at 0x8c70 to the
\`ret\`, under the AAPCS64 calling convention for
\`fn(&[u32; 8], &[u8], usize) -> [u32; 8]\` (x0 = state, x1/x2 = data
pointer/length, x3 = offset, x8 = result buffer).
-/
set_option linter.unusedSimpArgs false
namespace RpqBinary
open Spec Spec.SHA256 Program

/-- The \`na\` bytes at \`a\` and the \`nb\` bytes at \`b\` do not overlap. -/
def Sep (a : W64) (na : Nat) (b : W64) (nb : Nat) : Prop :=
  na ≤ (b - a).toNat ∧ nb ≤ (a - b).toNat

theorem sep_out (a b o : W64) (na nb : Nat) (hs : Sep a na b nb) (ho : o.toNat < nb) :
    na ≤ (b + o - a).toNat := by
  unfold Sep at hs; bv_omega

theorem read32_congr' (m m' : Mem) (a : W64)
    (h : ∀ k : W64, k.toNat < 4 → m (a + k) = m' (a + k)) : read32 m a = read32 m' a := by
  have e0 : m a = m' a := by simpa using h 0#64 (by decide)
  simp only [read32]
  rw [e0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem read64_congr' (m m' : Mem) (a : W64)
    (h : ∀ k : W64, k.toNat < 8 → m (a + k) = m' (a + k)) : read64 m a = read64 m' a := by
  simp only [read64]
  apply append_congr
  · apply read32_congr'; intro k hk; rw [BitVec.add_assoc]; exact h _ (by bv_omega)
  · apply read32_congr'; intro k hk; exact h k (by omega)

theorem byte_at (m : Mem) (A : W64) (l : List (BitVec 8)) (n : Nat)
    (h : ∀ k < n, m (A + BitVec.ofNat 64 k) = l[k]!) (j k : Nat) (hk : j + k < n) (hj : j < 2 ^ 32) :
    m (A + BitVec.ofNat 64 j + BitVec.ofNat 64 k) = l[j + k]! := by
  rw [BitVec.add_assoc, ofNat_add']; exact h _ hk

theorem kRead (m : Mem) (hK : ∀ i < 256, m (kAddr + BitVec.ofNat 64 i) = kBytes[i]!) :
    ∀ j < 64, read32 m (kAddr + BitVec.ofNat 64 (4 * j)) = K[j]! := by
  intro j hj
  have e0 : m (kAddr + BitVec.ofNat 64 (4 * j)) = kBytes[4 * j]! := hK _ (by omega)
  have e1 : m (kAddr + BitVec.ofNat 64 (4 * j) + 1) = kBytes[4 * j + 1]! :=
    byte_at m kAddr kBytes 256 hK (4 * j) 1 (by omega) (by omega)
  have e2 : m (kAddr + BitVec.ofNat 64 (4 * j) + 2) = kBytes[4 * j + 2]! :=
    byte_at m kAddr kBytes 256 hK (4 * j) 2 (by omega) (by omega)
  have e3 : m (kAddr + BitVec.ofNat 64 (4 * j) + 3) = kBytes[4 * j + 3]! :=
    byte_at m kAddr kBytes 256 hK (4 * j) 3 (by omega) (by omega)
  simp only [read32]
  rw [e0, e1, e2, e3]
  clear e0 e1 e2 e3 hK
  revert j
  decide

theorem blockWords_get (b : Bytes) (j : Nat) (hj : j < 16) :
    (blockWords b)[j]! = word b (4 * j) := by
  simp [blockWords, List.getElem!_eq_getElem?_getD, hj]

theorem compress_eq (st : List Word) (blk : Bytes) :
    compress st blk =
      let fin := (List.range' 0 64).foldl (fun s j => rnd K[j]! (schedule blk)[j]! s)
        (st[0]!, st[1]!, st[2]!, st[3]!, st[4]!, st[5]!, st[6]!, st[7]!)
      [st[0]! + fin.1, st[1]! + fin.2.1, st[2]! + fin.2.2.1, st[3]! + fin.2.2.2.1,
        st[4]! + fin.2.2.2.2.1, st[5]! + fin.2.2.2.2.2.1, st[6]! + fin.2.2.2.2.2.2.1,
        st[7]! + fin.2.2.2.2.2.2.2] := by
  unfold compress
  rw [List.range_eq_range']
  rfl

/-- The headline. From the entry of \`rpq_compress_portable\` with a 16-byte
aligned \`sp\`, the state words at x0, the block at \`x1 + x3\` with
\`x3 + 64 ≤ x2\`, the round constants at their link-time address, and the
0x270 bytes of stack below \`sp\` disjoint from the inputs and the result
buffer at x8, the code runs 3176 instructions without faulting and returns to
x30 with \`sp\`, x19-x30 restored, the result buffer holding
\`Spec.SHA256.compress st blk\`, and no other memory changed outside that stack. -/
theorem compress_portable_correct (s : S) (SP Sp D len off O : W64) (st : List Word) (blk : Bytes)
    (hpc : s.pc = compressEntry) (hsp : s.sp = SP) (hal : SP.toNat % 16 = 0) (hlo : 0x270 ≤ SP.toNat)
    (h0 : s.r 0 = Sp) (h1 : s.r 1 = D) (h2 : s.r 2 = len) (h3 : s.r 3 = off) (h8 : s.r 8 = O)
    (hlen : off.toNat + 64 ≤ len.toNat)
    (hblk : ∀ k < 64, s.mem (D + off + BitVec.ofNat 64 k) = blk[k]!)
    (hst : ∀ i < 8, read32 s.mem (Sp + BitVec.ofNat 64 (4 * i)) = st[i]!)
    (hK : ∀ i < 256, s.mem (kAddr + BitVec.ofNat 64 i) = kBytes[i]!)
    (sB : Sep (SP - 0x270#64) 0x270 (D + off) 64) (sS : Sep (SP - 0x270#64) 0x270 Sp 32)
    (sK : Sep (SP - 0x270#64) 0x270 kAddr 256) (sO : Sep (SP - 0x270#64) 0x270 O 32) :
    Runs 3176 s (fun t => t.pc = s.r 30 ∧ t.sp = SP ∧
      (∀ i < 8, read32 t.mem (O + BitVec.ofNat 64 (4 * i)) = (compress st blk)[i]!) ∧
      (∀ x, 0x270 ≤ (x - (SP - 0x270#64)).toNat → 32 ≤ (x - O).toNat → t.mem x = s.mem x) ∧
      ∀ j, 19 ≤ j → j < 31 → t.r j = s.r j) := by
  generalize hSb : SP - 0x270#64 = Sb at sB sS sK sO ⊢
  have hSP : SP = Sb + 0x270#64 := by rw [← hSb]; bv_omega
  subst hSP
  have hSbn : Sb.toNat + 0x270 < 2 ^ 64 := by bv_omega
  have halC : (Sb + 0x120#64).toNat % 16 = 0 := by bv_omega
  -- 1. prologue
  have p1 := comp_pro s (Sb + 0x120#64) Sp D len off O hpc (by rw [hsp]; bv_omega) halC h0 h1 h2 h3 h8 hlen
  have e : 3176 = 18 + (948 + (15 + (34 * 64 + 19))) := rfl
  rw [e]
  refine Runs.seq p1 ?_
  rintro s1 ⟨hpc1, hsp1, h301, h01, h11, h21, h81, h191, h201, h211, v29, v30, v28, v24, v23, v22,
    v21, v20, v19, hout1, hfr1⟩
  -- 2. schedule
  have hw : ∀ j < 16, read32 s1.mem (D + off + BitVec.ofNat 64 (4 * j)) =
      read32 s.mem (D + off + BitVec.ofNat 64 (4 * j)) := by
    intro j hj; apply read32_congr'; intro k hk
    apply hout1; rw [BitVec.add_assoc]
    have := sep_out Sb (D + off) (BitVec.ofNat 64 (4 * j) + k) 0x270 64 sB (by bv_omega)
    bv_omega
  have hW16 : ∀ j < 16, bswap (read32 s.mem (D + off + BitVec.ofNat 64 (4 * j))) = (schedule blk)[j]! := by
    intro j hj
    rw [schedule_lt16 _ _ hj, blockWords_get _ _ hj]
    have e0 : s.mem (D + off + BitVec.ofNat 64 (4 * j)) = blk[4 * j]! := hblk _ (by omega)
    have e1 : s.mem (D + off + BitVec.ofNat 64 (4 * j) + 1) = blk[4 * j + 1]! :=
      byte_at s.mem (D + off) blk 64 hblk (4 * j) 1 (by omega) (by omega)
    have e2 : s.mem (D + off + BitVec.ofNat 64 (4 * j) + 2) = blk[4 * j + 2]! :=
      byte_at s.mem (D + off) blk 64 hblk (4 * j) 2 (by omega) (by omega)
    have e3 : s.mem (D + off + BitVec.ofNat 64 (4 * j) + 3) = blk[4 * j + 3]! :=
      byte_at s.mem (D + off) blk 64 hblk (4 * j) 3 (by omega) (by omega)
    simp only [bswap, read32]
    rw [rev_bytes, e0, e1, e2, e3]
    rfl
  have p2 := sched_full s1 (Sb + 0x120#64) (D + off) D off len
    (fun j => read32 s.mem (D + off + BitVec.ofNat 64 (4 * j))) (fun j => (schedule blk)[j]!)
    hpc1 hsp1 halC (by bv_omega) (by bv_omega) h01 h11 h21 h81 rfl (fun c => by rw [BitVec.add_assoc])
    hlen (by unfold Sep at sB; bv_omega) (by unfold Sep at sB; bv_omega) hw hW16
    (fun t h1 h2 => schedule_ge16 blk t h1 h2)
  refine Runs.seq p2 ?_
  rintro s2 ⟨hpc2, hsp2, hW2, hout2, hfr2⟩
  have hkeep2 : ∀ x, 0x270 ≤ (x - Sb).toNat → s2.mem x = s.mem x := by
    intro x hx
    rw [hout2 x (by bv_omega), hout1 x (by bv_omega)]
  -- 3. state loads
  have hst2 : ∀ i < 8, read32 s2.mem (Sp + BitVec.ofNat 64 (4 * i)) = st[i]! := by
    intro i hi; rw [← hst i hi]; apply read32_congr'; intro k hk
    apply hkeep2; rw [BitVec.add_assoc]
    exact sep_out Sb Sp (BitVec.ofNat 64 (4 * i) + k) 0x270 32 sS (by bv_omega)
  have p3 := comp_load s2 Sp (fun i => st[i]!) (by rw [hpc2, h301])
    (by rw [hfr2 20 (by decide), h201]) hst2
  refine Runs.seq p3 ?_
  rintro s3 ⟨hpc3, hr3, h133, h33, h123, h143, h83, h93, h103, h113, h163, h153, hsp3, hm3, hfr3⟩
  -- 4. the 64 rounds
  have hk3 : ∀ j < 64, read32 s3.mem (s3.r 3 + BitVec.ofNat 64 (4 * j)) = K[j]! := by
    intro j hj; rw [h33, hm3, ← kRead s.mem hK j hj]; apply read32_congr'; intro k hk
    apply hkeep2; rw [BitVec.add_assoc]
    exact sep_out Sb kAddr (BitVec.ofNat 64 (4 * j) + k) 0x270 256 sK (by bv_omega)
  have hw3 : ∀ j < 64, read32 s3.mem (s3.r 21 + BitVec.ofNat 64 (4 * j)) = (schedule blk)[j]! := by
    intro j hj
    rw [hfr3 21 (by decide), hfr2 21 (by decide), h211, hm3]
    exact hW2 j hj
  have p4 := round_loop (fun j => K[j]!) (fun j => (schedule blk)[j]!) 64 s3 _ 0 (by decide) rfl hpc3 hr3
    (by rw [h133]) hk3 hw3
  refine Runs.seq p4 ?_
  rintro s4 ⟨hpc4, hr4, h54, h24, -, hsp4, hm4, hfr4⟩
  -- 5. epilogue
  have r4 : ∀ j, j ∉ roundClob → j ∉ loadClob → s4.r j = s2.r j := fun j a b => by
    rw [hfr4 j a, hfr3 j b]
  have p5 := comp_epi s4 (Sb + 0x120#64) O (fun i => st[i]!) _ hpc4 (by rw [hsp4, hsp3, hsp2]) halC hr4 h54 h24
    (by rw [hfr4 12 (by decide), h123]) (by rw [hfr4 14 (by decide), h143])
    (by rw [hfr4 8 (by decide), h83]) (by rw [hfr4 9 (by decide), h93])
    (by rw [hfr4 10 (by decide), h103]) (by rw [hfr4 11 (by decide), h113])
    (by rw [hfr4 16 (by decide), h163]) (by rw [hfr4 15 (by decide), h153])
    (by rw [r4 19 (by decide) (by decide), hfr2 19 (by decide), h191])
    (by unfold Sep at sO; bv_omega) (by unfold Sep at sO; bv_omega)
  refine Runs.mono p5 ?_
  rintro s5 ⟨hpc5, hsp5, o0, o1, o2, o3, o4, o5, o6, o7, hout5, g29, g30, g28, g24, g23, g22, g21, g20,
    g19, hfr5⟩
  have hm42 : s4.mem = s2.mem := by rw [hm4, hm3]
  have sv : ∀ c : W64, 0x100 ≤ c.toNat → c.toNat + 8 ≤ 0x150 →
      read64 s4.mem (Sb + 0x120#64 + c) = read64 s1.mem (Sb + 0x120#64 + c) := by
    intro c hc1 hc2; rw [hm42]; apply read64_congr'; intro k hk
    apply hout2; bv_omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hpc5, sv _ (by decide) (by decide), v30]
  · rw [hsp5]; bv_omega
  · intro i hi
    rw [compress_eq]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> subst h <;>
      simp only [Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.add_zero, List.getElem!_cons_zero,
        List.getElem!_cons_succ] at * <;>
      first
      | (rw [o0]; exact BitVec.add_comm _ _) | (rw [o1]; exact BitVec.add_comm _ _)
      | (rw [o2]; exact BitVec.add_comm _ _) | (rw [o3]; exact BitVec.add_comm _ _)
      | (rw [o4]; exact BitVec.add_comm _ _) | (rw [o5]; exact BitVec.add_comm _ _)
      | (rw [o6]; exact BitVec.add_comm _ _) | (rw [o7]; exact BitVec.add_comm _ _)
  · intro x hx hxO
    rw [hout5 x hxO, hm42, hkeep2 x hx]
  · intro j hj1 hj2
    have : j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨
      j = 29 ∨ j = 30 := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
    · rw [g19, sv _ (by decide) (by decide), v19]
    · rw [g20, sv _ (by decide) (by decide), v20]
    · rw [g21, sv _ (by decide) (by decide), v21]
    · rw [g22, sv _ (by decide) (by decide), v22]
    · rw [g23, sv _ (by decide) (by decide), v23]
    · rw [g24, sv _ (by decide) (by decide), v24]
    all_goals first
      | (rw [hfr5 _ (by decide), r4 _ (by decide) (by decide), hfr2 _ (by decide), hfr1 _ (by decide)])
      | (rw [g28, sv _ (by decide) (by decide), v28])
      | (rw [g29, sv _ (by decide) (by decide), v29])
      | (rw [g30, sv _ (by decide) (by decide), v30])

end RpqBinary
