import SlhDsaGateB.Sponge

/-! SHAKE-128s message processing. The two extracted range loops consume
one group or one fragment per step, preserving their concatenation order. -/

namespace SlhDsaGateB
open Aeneas Aeneas.Std Result
open slh_dsa_gate_b
open Spec.Fips205
open Sponge
open slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite

abbrev Block := Array Std.U8 16#usize
abbrev Key := slh_dsa.signing_key.SigningKey
abbrev Sig := slh_dsa.signature_encoding.Signature
abbrev Cache := slh_dsa.cache.HypertreeCache
abbrev Buf := Slice Std.U8
abbrev Parts := Slice (Slice Buf)

def sliceBytes (b : Buf) : Bytes := b.val.map u8ToByte

def messageBytes (parts : Parts) : Bytes :=
  parts.val.flatMap fun group => group.val.flatMap sliceBytes

private def flattenGroup (g : Slice Buf) := g.val.flatMap sliceBytes

open ControlFlow slh_dsa.hashes.shake
private abbrev HashState := _root_.slh_dsa_gate_b.shake.Shake
private abbrev Indices := core.ops.range.Range Usize

/-- Induction on the remaining slice for either generated range-loop body.
The step hypotheses below are proved by reducing those bodies, not by
postulating a correspondence between two message loops. -/
private theorem absorb_range {α : Type} (xs : Slice α) (flat : α → Bytes)
    (body : Indices → HashState → Result (ControlFlow (Indices × HashState) HashState))
    (finish : ∀ (i : Usize) s, xs.len.val ≤ i.val → body ⟨i, xs.len⟩ s = ok (done s))
    (advance : ∀ (i j : Usize) (x : α) (s : HashState) (acc : Bytes),
      Mono.range_next_usize ⟨i, xs.len⟩ = ok (some i, ⟨j, xs.len⟩) →
      xs.index_usize i = ok x → Shake256AbsorbingInv acc s →
      ∃ t, body ⟨i, xs.len⟩ s = ok (cont (⟨j, xs.len⟩, t)) ∧
        Shake256AbsorbingInv (acc ++ flat x) t)
    (rest : List α) (i : Usize) (hr : xs.val.drop i.val = rest)
    {acc : Bytes} {s : HashState} (hinv : Shake256AbsorbingInv acc s) :
    ∃ t, loop (fun (it, h) => body it h) (⟨i, xs.len⟩, s) = ok t ∧
      Shake256AbsorbingInv (acc ++ rest.flatMap flat) t := by
  induction rest generalizing i s acc with
  | nil =>
    refine ⟨s, loop_step_done ?_, by simpa using hinv⟩
    exact finish i s (List.drop_eq_nil_iff.mp hr)
  | cons x rest ih =>
    have hi : i.val < xs.val.length := by
      have he := congrArg List.length hr
      rw [List.length_drop, List.length_cons] at he
      omega
    rw [List.drop_eq_getElem_cons hi, List.cons.injEq] at hr
    let j : Usize := ⟨BitVec.ofNat System.Platform.numBits (i.val + 1)⟩
    have hj : j.val = i.val + 1 := by
      have hlen : xs.val.length < 2 ^ System.Platform.numBits := xs.len.hBounds
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨y, hy, ey⟩ := of_wp (Slice.index_usize_spec xs i hi)
    have hx : xs.index_usize i = ok x := by rw [hy, ey, hr.1]
    obtain ⟨t, ht, hv⟩ := advance i j x s acc (range_next_usize_lt i xs.len hi) hx hinv
    obtain ⟨out, ho, hres⟩ := ih j (by rw [hj, hr.2]) hv
    refine ⟨out, loop_step_cont (a' := (⟨j, xs.len⟩, t)) ht ho, ?_⟩
    simpa only [List.flatMap_cons, List.append_assoc] using hres

variable (c : Calls)

theorem update_msg_group_spec (hp : Shake256Correct c) (xs : Slice Buf)
    {acc : Bytes} {s : HashState} (hinv : Shake256AbsorbingInv acc s) :
    ∃ s', absorb_parts c s xs = ok s' ∧
      Shake256AbsorbingInv (acc ++ flattenGroup xs) s' := by
  unfold absorb_parts Mono.range_into_iter
  rw [bind_ok]
  unfold absorb_parts_loop flattenGroup
  refine absorb_range xs sliceBytes (absorb_parts_loop.body c xs) ?_ ?_ xs.val 0#usize rfl hinv
  · intro i h hi
    rw [absorb_parts_loop.body, range_next_usize_ge _ _ hi, bind_ok_pair]
  · intro i j b h a hn hx hs
    obtain ⟨t, ht, hv⟩ := shake256_update_spec c hp hs b
    refine ⟨t, ?_, hv⟩
    simp only [absorb_parts_loop.body, hn, Aeneas.Std.uncurry, bind_ok, hx,
      SharedSliceU8.Insts.CoreConvertAsRefSliceU8.as_ref, ht]

theorem update_msg_parts_spec (hp : Shake256Correct c) (xs : Parts)
    {acc : Bytes} {s : HashState} (hinv : Shake256AbsorbingInv acc s) :
    ∃ s', absorb_msg c s xs = ok s' ∧
      Shake256AbsorbingInv (acc ++ messageBytes xs) s' := by
  unfold absorb_msg Mono.range_into_iter
  rw [bind_ok]
  unfold absorb_msg_loop messageBytes
  refine absorb_range xs flattenGroup (absorb_msg_loop.body c xs) ?_ ?_ xs.val 0#usize rfl hinv
  · intro i h hi
    rw [absorb_msg_loop.body, range_next_usize_ge _ _ hi, bind_ok_pair]
  · intro i j group h a hn hx hs
    obtain ⟨t, ht, hv⟩ := update_msg_group_spec c hp group hs
    refine ⟨t, ?_, hv⟩
    simp only [absorb_msg_loop.body, hn, Aeneas.Std.uncurry, bind_ok, hx, ht]

theorem prf_msg_refines_fips (hp : Shake256Correct c) (prf rand : Block) (msg : Parts) : ∃ out,
    prf_msg c prf rand msg = ok out ∧
    bytes out = PRFmsg shake_128s (bytes prf) (bytes rand) (messageBytes msg) := by
  obtain ⟨h0, hh0, hi0⟩ := shake256_default_spec
  obtain ⟨h1, hh1, hi1⟩ := shake256_update_spec c hp hi0 (Array.to_slice prf)
  obtain ⟨h2, hh2, hi2⟩ := shake256_update_spec c hp hi1 (Array.to_slice rand)
  obtain ⟨sp, hsp, hacc⟩ := update_msg_parts_spec c hp msg hi2
  let buf : Array Std.U8 16#usize := Array.repeat 16#usize 0#u8
  obtain ⟨s, hs, hlen, he⟩ :=
    shake256_finalize_xof_into_spec c hp hacc (Array.to_slice buf) (by simp [Array.to_slice, buf.property])
  have hbuf : (Aeneas.Std.Mono.ha_default : Result (Array Std.U8 16#usize)) = ok buf := by
    simp [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default, buf]
  refine ⟨buf.from_slice s, ?_, ?_⟩
  · unfold prf_msg Aeneas.Std.Mono.ha_as_slice Aeneas.Std.Mono.ha_as_mut_slice Array.to_slice_mut
      slh_dsa.signing_key.SkPrf.Insts.CoreConvertAsRefSliceU8.as_ref
      ArrayU816.Insts.CoreConvertAsRefSliceU8.as_ref
      digest.Update.chain.default SharedSliceU8.Insts.CoreConvertAsRefSliceU8.as_ref
    simp only [hh0, bind_ok, hh1, hh2, hsp, hbuf, Aeneas.Std.uncurry, hs]
  · have hfrom : (buf.from_slice s).val = s.val := by
      unfold Array.from_slice
      rw [dite_eq_left (by simpa [Array.to_slice, buf.property] using hlen)]
      simp
    unfold bytes
    rw [hfrom, he]
    simp only [Array.to_slice, Slice.from_val, buf.property, List.nil_append]
    rfl

theorem h_msg_refines_fips (hp : Shake256Correct c) (rand pk root : Block) (msg : Parts) : ∃ out,
    h_msg c rand pk root msg = ok out ∧
    bytes out = Hmsg shake_128s (bytes rand) (bytes pk) (bytes root) (messageBytes msg) := by
  obtain ⟨h0, hh0, hi0⟩ := shake256_default_spec
  obtain ⟨h1, hh1, hi1⟩ := shake256_update_spec c hp hi0 (Array.to_slice rand)
  obtain ⟨h2, hh2, hi2⟩ := shake256_update_spec c hp hi1 (Array.to_slice pk)
  obtain ⟨h3, hh3, hi3⟩ := shake256_update_spec c hp hi2 (Array.to_slice root)
  obtain ⟨sp, hsp, hacc⟩ := update_msg_parts_spec c hp msg hi3
  let buf : Array Std.U8 30#usize := Array.repeat 30#usize 0#u8
  obtain ⟨s, hs, hlen, he⟩ :=
    shake256_finalize_xof_into_spec c hp hacc (Array.to_slice buf) (by simp [Array.to_slice, buf.property])
  have hbuf : (Aeneas.Std.Mono.ha_default : Result (Array Std.U8 30#usize)) = ok buf := by
    simp [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default, buf]
  refine ⟨buf.from_slice s, ?_, ?_⟩
  · unfold h_msg Aeneas.Std.Mono.ha_as_slice Aeneas.Std.Mono.ha_as_mut_slice Array.to_slice_mut
      slh_dsa.verifying_key.PkSeed.Insts.CoreConvertAsRefSliceU8.as_ref
      ArrayU816.Insts.CoreConvertAsRefSliceU8.as_ref
      digest.Update.chain.default SharedSliceU8.Insts.CoreConvertAsRefSliceU8.as_ref
    simp only [hh0, bind_ok, hh1, hh2, hh3, hsp, hbuf, Aeneas.Std.uncurry, hs]
  · have hfrom : (buf.from_slice s).val = s.val := by
      unfold Array.from_slice
      rw [dite_eq_left (by simpa [Array.to_slice, buf.property] using hlen)]
      simp
    unfold bytes
    rw [hfrom, he]
    simp only [Array.to_slice, Slice.from_val, buf.property, List.nil_append]
    rfl

end SlhDsaGateB
