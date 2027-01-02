import Aeneas
import Spec.Fips205

namespace SlhKeygenRelease.Wire
open Aeneas Aeneas.Std Result

def byte (b : Std.U8) : UInt8 := UInt8.ofBitVec b.bv

def bytes (s : Slice Std.U8) : List UInt8 := s.val.map byte

theorem usize_add_ok (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ c : Usize, (a + b : Result Usize) = ok c ∧ c.val = a.val + b.val := by
  change ∃ c, UScalar.tryMk .Usize (a.val + b.val) = ok c ∧ c.val = a.val + b.val
  have ht := UScalar.tryMkOpt_eq .Usize (a.val + b.val)
  unfold UScalar.tryMk
  cases hopt : UScalar.tryMkOpt .Usize (a.val + b.val) with
  | none => rw [hopt] at ht; exfalso; apply ht; unfold UScalar.inBounds; scalar_tac
  | some v => rw [hopt] at ht; exact ⟨v, rfl, ht.1⟩

theorem usize_mul_ok (a b : Usize) (h : a.val * b.val ≤ Usize.max) :
    ∃ c : Usize, (a * b : Result Usize) = ok c ∧ c.val = a.val * b.val := by
  change ∃ c, UScalar.tryMk .Usize (a.val * b.val) = ok c ∧ c.val = a.val * b.val
  have ht := UScalar.tryMkOpt_eq .Usize (a.val * b.val)
  unfold UScalar.tryMk
  cases hopt : UScalar.tryMkOpt .Usize (a.val * b.val) with
  | none => rw [hopt] at ht; exfalso; apply ht; unfold UScalar.inBounds; scalar_tac
  | some v => rw [hopt] at ht; exact ⟨v, rfl, ht.1⟩

/- The release MIR uses wrapping arithmetic for dynamic slice offsets.
Transport the existing bounds through the exact-width bitvector operations;
the range iterator and type-level SIZE constants still use checked arithmetic. -/
theorem wrapping_add_ok (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ c : Usize, Usize.wrapping_add a b = c ∧ c.val = a.val + b.val := by
  obtain ⟨c, _, hv⟩ := usize_add_ok a b h
  refine ⟨c, UScalar.eq_of_val_eq ?_, hv⟩
  rw [Usize.wrapping_add_val_eq, UScalar.size_def, ← hv, Nat.mod_eq_of_lt c.hBounds]

theorem wrapping_mul_ok (a b : Usize) (h : a.val * b.val ≤ Usize.max) :
    ∃ c : Usize, Usize.wrapping_mul a b = c ∧ c.val = a.val * b.val := by
  obtain ⟨c, _, hv⟩ := usize_mul_ok a b h
  refine ⟨c, UScalar.eq_of_val_eq ?_, hv⟩
  rw [Usize.wrapping_mul_val_eq, UScalar.size_def, ← hv, Nat.mod_eq_of_lt c.hBounds]

theorem range_next_lt (lo hi : Usize) (h : lo.val < hi.val) :
    ∃ lo' : Usize,
      Aeneas.Std.Mono.range_next_usize { start := lo, «end» := hi } =
        ok (some lo, { start := lo', «end» := hi }) ∧
      lo'.val = lo.val + 1 := by
  unfold Aeneas.Std.Mono.range_next_usize
  have hlt : lo < hi := h
  obtain ⟨lo', hadd, hval⟩ := usize_add_ok lo 1#usize (by scalar_tac)
  refine ⟨lo', ?_, hval⟩
  simp only [hlt, ↓reduceIte, hadd, bind_ok]

theorem range_next_ge (lo hi : Usize) (h : ¬ lo.val < hi.val) :
    Aeneas.Std.Mono.range_next_usize { start := lo, «end» := hi } =
      ok (none, { start := lo, «end» := hi }) := by
  unfold Aeneas.Std.Mono.range_next_usize
  have hge : ¬ lo < hi := h
  simp only [hge, ↓reduceIte]

end SlhKeygenRelease.Wire
