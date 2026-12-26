import Ct.Tactic
import Ct.Util
import Ct.Erase

/-!
# Constant time: `encoding.rs` (generic part)

(Adapted from the single-set tree's `lean/Ct/Encoding.lean`: here the codec is generic, with the DER
prefix and the buffers as slices; the per-set wrappers and the headline statements are in
`Ct/Sets/*.lean`.)

* `secret_keys_equal`: nothing about the two keys reaches the trace (the loop reads every byte
  and only combines them with `^` and `|`); only their lengths.
* `der_encode`: nothing about the key (or the previous contents of the output buffer) reaches
  the trace; only the prefix (public, a constant of the set) and the lengths.
* `secret_key_from`, `public_key_from`, `signature_len_ok`: the trace is determined by the
  input's length (and the buffer's).
* `der_decode`: the trace is determined by the input's length and its first `|prefix|` bytes,
  the ASN.1 structure that precedes the key. Where the input first differs from the expected
  prefix is revealed; the key bytes are not.
-/

open Aeneas Aeneas.Std Ct

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Ct.Encoding

open slhdsa_leak

/-! ## Lengths only -/

@[ct_rel] theorem secret_key_from (b b' sk sk' : Slice U8) (h : b.length = b'.length)
    (hs : sk.length = sk'.length) :
    Rel (encoding.secret_key_from b sk) (encoding.secret_key_from b' sk')
      (fun p q => p.1 = q.1 ∧ p.2.length = q.2.length) := by
  unfold encoding.secret_key_from
  simp only [(Ct.Facts.slice_len_congr h).symm, (Ct.Facts.slice_len_congr hs).symm]
  ct_steps
  all_goals ct_side

@[ct_rel] theorem public_key_from (b b' pk pk' : Slice U8) (h : b.length = b'.length)
    (hs : pk.length = pk'.length) :
    Rel (encoding.public_key_from b pk) (encoding.public_key_from b' pk')
      (fun p q => p.1 = q.1 ∧ p.2.length = q.2.length) := by
  unfold encoding.public_key_from
  simp only [(Ct.Facts.slice_len_congr h).symm, (Ct.Facts.slice_len_congr hs).symm]
  ct_steps
  all_goals ct_side

@[ct_rel] theorem signature_len_ok (p : slhdsa.params.Params) (b b' : Slice U8)
    (h : b.length = b'.length) :
    Rel (encoding.signature_len_ok p b) (encoding.signature_len_ok p b') (fun _ _ => True) := by
  unfold encoding.signature_len_ok
  simp only [(Ct.Facts.slice_len_congr h).symm]
  ct_steps

/-! ## Nothing but lengths -/

@[ct_rel] theorem secret_keys_equal (a b a' b' : Slice U8) (ha : a.length = a'.length)
    (hb : b.length = b'.length) :
    Rel (encoding.secret_keys_equal a b) (encoding.secret_keys_equal a' b') (fun _ _ => True) := by
  unfold encoding.secret_keys_equal
  simp only [slhdsa_leak.Slice.Insts.CtutilsTraitsCt_eqCtEqSlice.ct_eq,
    slhdsa_leak.ctutils.choice.Choice.to_bool]
  refine Rel.bind_prim (by simp [ha, hb]) (fun _ _ _ _ => ?_)
  intro a t₁ b t₂ h1 h2; obtain ⟨_, rfl⟩ := Leak.prim_eq_ok.mp h1; obtain ⟨_, rfl⟩ := Leak.prim_eq_ok.mp h2; exact ⟨rfl, trivial⟩

set_option maxHeartbeats 1000000 in
@[ct_rel] theorem der_encode (pre key key' out out' : Slice U8) (hk : key.length = key'.length)
    (ho : out.length = out'.length) :
    Rel (encoding.der_encode pre key out) (encoding.der_encode pre key' out')
      (fun p q => p.length = q.length) := by
  unfold encoding.der_encode
  simp only [(Ct.Facts.slice_len_congr hk).symm]
  ct_steps
  all_goals first | ct_side | (ct_facts; ct_facts_get; simp_all)

/-! ## The decoder: the length and the prefix -/

theorem slice_index_ok {s : Slice U8} {i : Usize} {x : U8}
    (h : Aeneas.Std.Slice.index_usize s i = Aeneas.Std.Result.ok x) :
    x = s.val[i.val]! := by
  simp only [Aeneas.Std.Slice.index_usize] at h
  split at h
  · simp at h
  · rename_i y hy
    simp only [Aeneas.Std.Result.ok.injEq] at h
    subst h
    rw [Aeneas.Std.Slice.getElem?_Usize_eq] at hy
    simp [List.getElem!_eq_getElem?_getD, hy]

/-- `byte_at` of two slices that agree at the index gives the same byte. -/
theorem get_byte_eq (s s' : Slice U8) (i : Usize) (msg : Str) (h : s.length = s'.length)
    (he : i.val < s.length → s.val[i.val]! = s'.val[i.val]!) :
    Rel (do let o ← slhdsa_leak.core.slice.Slice.get (slhdsa_leak.core.slice.index.SliceIndexUsizeSlice U8) s i
            slhdsa_leak.core.option.Option.expect o msg)
        (do let o ← slhdsa_leak.core.slice.Slice.get (slhdsa_leak.core.slice.index.SliceIndexUsizeSlice U8) s' i
            slhdsa_leak.core.option.Option.expect o msg)
        (fun x y => x = y) := by
  refine Rel.bind_prim (by simp [h]) (fun o o' ho ho' => ?_)
  simp only [Aeneas.Std.core.slice.Slice.get,
    Aeneas.Std.core.slice.index.Usize.get, Aeneas.Std.Result.ok.injEq] at ho ho'
  subst ho ho'
  by_cases hi : i.val < s.length
  · have hi' : i.val < s'.length := h ▸ hi
    have e := he hi
    simp only [Slice.length] at hi hi'
    rw [Aeneas.Std.Slice.getElem?_Usize_eq, Aeneas.Std.Slice.getElem?_Usize_eq,
      List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi']
    refine Rel.mono (Rel.prim rfl) (fun a b hab => ?_)
    obtain ⟨ha, hb⟩ := hab
    simp only [Ct.Util.expect_ok, Option.some.injEq] at ha hb
    subst ha hb
    simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hi'] using e
  · have hi' : ¬ i.val < s'.length := h ▸ hi
    simp only [Slice.length, not_lt] at hi hi'
    rw [Aeneas.Std.Slice.getElem?_Usize_eq, Aeneas.Std.Slice.getElem?_Usize_eq,
      List.getElem?_eq_none hi, List.getElem?_eq_none hi']
    refine Rel.mono (Rel.prim rfl) (fun a b hab => ?_)
    simp [Ct.Util.expect_ok] at hab

theorem der_decode_loop_body (pre der der' key key' : Slice U8) (l : Usize) (i : Usize)
    (h : der.length = der'.length) (hk : key.length = key'.length)
    (hp : ∀ j < l.val, der.val[j]! = der'.val[j]!) :
    Rel (encoding.der_decode_loop.body pre der key l i)
      (encoding.der_decode_loop.body pre der' key' l i)
      (CFRel (fun p q => p = q) (fun p q => p.1 = q.1)) := by
  unfold encoding.der_decode_loop.body
  refine Rel.cond rfl (fun hlt _ => ?_) (fun _ _ => ?_)
  · refine Rel.bind_prim (by simp [h]) (fun o o' ho ho' => ?_)
    simp only [Aeneas.Std.core.slice.Slice.get,
      Aeneas.Std.core.slice.index.Usize.get, Aeneas.Std.Slice.getElem?_Usize_eq,
      Aeneas.Std.Result.ok.injEq] at ho ho'
    subst ho ho'
    have hlt' : i.val < l.val := by simpa [UScalar.lt_equiv] using hlt
    have hxy_rel : Rel
        (slhdsa_leak.core.option.Option.expect der.val[i.val]? (toStr "i < l <= der.len()"))
        (slhdsa_leak.core.option.Option.expect der'.val[i.val]? (toStr "i < l <= der.len()"))
        (fun x y => x = y) := by
      by_cases hi : i.val < der.length
      · have hi' : i.val < der'.length := h ▸ hi
        have e := hp i.val hlt'
        simp only [Slice.length] at hi hi'
        rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi']
        refine Rel.mono (Rel.prim rfl) (fun a b hab => ?_)
        obtain ⟨ha, hb⟩ := hab
        simp only [Ct.Util.expect_ok, Option.some.injEq] at ha hb
        subst ha hb
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem hi'] using e
      · have hi' : ¬ i.val < der'.length := h ▸ hi
        simp only [Slice.length, not_lt] at hi hi'
        rw [List.getElem?_eq_none hi, List.getElem?_eq_none hi']
        refine Rel.mono (Rel.prim rfl) (fun a b hab => ?_)
        simp [Ct.Util.expect_ok] at hab
    refine Rel.bind hxy_rel (fun x y hxy => ?_)
    subst hxy
    ct_steps
    all_goals first | ct_side | (ct_facts; simp_all)
  · ct_steps
    all_goals first | ct_side | (ct_facts; ct_facts_get; simp_all)

@[ct_rel] theorem der_decode_loop (pre der der' key key' : Slice U8) (l : Usize) (i : Usize)
    (h : der.length = der'.length) (hk : key.length = key'.length)
    (hp : ∀ j < l.val, der.val[j]! = der'.val[j]!) :
    Rel (encoding.der_decode_loop pre der key l i) (encoding.der_decode_loop pre der' key' l i)
      (fun p q => p.1 = q.1) := by
  unfold encoding.der_decode_loop
  refine Rel.loop (fun p q => p = q) ?_ rfl
  rintro j j' (rfl : j = j')
  exact der_decode_loop_body pre der der' key key' l j h hk hp

@[ct_rel] theorem der_decode (pre der der' key key' : Slice U8) (h : der.length = der'.length)
    (hk : key.length = key'.length) (hp : ∀ j < pre.length, der.val[j]! = der'.val[j]!) :
    Rel (encoding.der_decode pre der key) (encoding.der_decode pre der' key')
      (fun p q => p.1 = q.1) := by
  unfold encoding.der_decode
  simp only [(Ct.Facts.slice_len_congr h).symm, (Ct.Facts.slice_len_congr hk).symm]
  ct_steps
  all_goals first | ct_side | skip

theorem getElem!_of_take_eq {l l' : List U8} {n : Nat} (h : l.take n = l'.take n) :
    ∀ j < n, l[j]! = l'[j]! := by
  intro j hj
  have := congrArg (fun x : List U8 => x[j]?) h
  simp only [List.getElem?_take, hj, ite_true] at this
  simp [List.getElem!_eq_getElem?_getD, this]

end Ct.Encoding
