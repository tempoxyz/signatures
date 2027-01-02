import Release.Worker
import Release.Randomizer

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.parallel_sign
open slh_dsa_gate_b.slh_dsa.parallel_sign.SigningKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
open SlhSignRelease SlhSignRelease.Direct
namespace SlhParallel
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

theorem parallel_context_too_long (k : Key) (m ctx : Slice U8) (opt : Option (Slice U8))
    (hc : 255 < ctx.val.length) :
    slh_dsa_gate_b.parallel_sign k m ctx opt = ok (.Err ()) := by
  have hmax : UScalar.max .U8 = 255 := by scalar_tac
  have hn : ¬ctx.len.val ≤ UScalar.max .U8 := by simp [hmax, Slice.len, hc]
  unfold slh_dsa_gate_b.parallel_sign try_sign_parallel_with_context
  simp only [lift, bind_ok, Mono.try_u8, core.num.tryFromUScalar, ite_eq_right hn]
  simp only [slh_dsa_gate_b.core.result.Result.map_err, Aeneas.Std.core.result.Result.map_err,
    bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, Mono.result_from_residual, Mono.MonoFrom.fromVal]

theorem parallel_randomizer_wrong_size (k : Key) (m ctx r : Slice U8)
    (h : r.val.length ≠ 16) : slh_dsa_gate_b.parallel_sign k m ctx (some r) = ok (.Err ()) := by
  by_cases hc : 255 < ctx.val.length
  · exact parallel_context_too_long k m ctx _ hc
  have hmax : UScalar.max .U8 = 255 := by scalar_tac
  have hn : ctx.len.val ≤ UScalar.max .U8 := by simp [hmax, Slice.len]; omega
  have hr : (r.len != 16#usize) = true := by simp [bne_iff_ne, h]
  have invalid : slh_dsa_gate_b.core.option.Option.is_some_and (some r) () = ok true := by
    change ok (r.len != 16#usize) = _
    rw [hr]
  unfold slh_dsa_gate_b.parallel_sign try_sign_parallel_with_context
  simp only [lift, bind_ok, Mono.try_u8, core.num.tryFromUScalar, ite_eq_left hn,
    slh_dsa_gate_b.core.result.Result.map_err, Aeneas.Std.core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch, invalid, ↓reduceIte]
  simp only [signature.error.Error.new, signature.error.Error.Insts.CoreDefaultDefault.default, bind_ok]


abbrev Digest := Array U8 21#usize
abbrev Answer := core.result.Result Sig signature.error.Error

/-- The actual generated calls after splitting the digest. In particular
    the map is instantiated with run_job, not a byte-level specification. -/
noncomputable def finish (k : Key) (s : Suite) (r : Node) (md : Digest)
    (tree : U64) (leaf : U32) : Result Answer := do
  let a := forsStart tree leaf
  let coords ← compute_layer_coords tree leaf
  let jobs ← build_jobs md coords.slice
  let outputs ← Indexed.collect (run_job s k.sk_seed a) jobs.val
  let it ← core.slice.Slice.iter outputs.slice
  let (fs, it') ← collect_fors it
  let cf ← core.result.Result.Insts.CoreOpsTry.branch fs
  match cf with
  | .Continue fs =>
    let pk ← slh_dsa.fors.ForsParams.fors_pk_from_sig.default s fs md a
    let (ht, _) ← assemble_hypertree s it' coords.slice pk
    let ch ← core.result.Result.Insts.CoreOpsTry.branch ht
    match ch with
    | .Continue ht => ok (.Ok ⟨r,fs,ht⟩)
    | .Break residual => Mono.result_from_residual residual
  | .Break residual => Mono.result_from_residual residual

theorem to_jobs (k : Key) (m ctx : Slice U8) (opt : Option Node)
    (hc : ctx.val.length ≤ 255) :
    let rnd := opt.getD k.verifying_key.pk_seed
    let msg := framedMessage m ctx
    let d := digestBytes k msg rnd
    ∃ (s : Suite) (r : Node) (md : Digest) (tree : U64) (leaf : U32),
      Prepared s (secret k).pkSeed ∧ Split.bytes r = randomizer k msg rnd ∧
      Split.bytes md = d.take 21 ∧ tree.val = digestTree shake_128s d ∧
      leaf.val = digestLeaf shake_128s d ∧ tree.val < 2^54 ∧ leaf.val < 2^9 ∧
      slh_dsa_gate_b.parallel_sign k m ctx (opt.map Array.to_slice) = finish k s r md tree leaf ∧
      Spec.Fips205.sign shake_128s (encodeSk (secret k)) (bytes m) (bytes ctx) (Split.bytes rnd) =
        some (Split.bytes r ++ specSuffix k (Split.bytes md) tree.val leaf.val) := by
  intro rnd msg d
  have hmax : UScalar.max .U8 = 255 := by scalar_tac
  have hn : ctx.len.val ≤ UScalar.max .U8 := by simpa [hmax, Slice.len] using hc
  have e : Sponge.message (framed m ctx) = msg := framed_bytes m ctx
  obtain ⟨s,hs,es⟩ := new_from_pk_seed_refines k.verifying_key.pk_seed
  obtain ⟨r,hr,er⟩ := prf_msg_refines k.sk_prf rnd (framed m ctx)
  obtain ⟨digest,hd,ed⟩ := h_msg_refines r k.verifying_key.pk_seed k.verifying_key.pk_root (framed m ctx)
  obtain ⟨md,tree,leaf,hsp,em,et,el⟩ := Split.split_digest_refines_fips digest
  rw [e] at er ed
  rw [er] at ed
  change Split.bytes digest = d at ed
  change Split.bytes r = randomizer k msg rnd at er
  rw [ed] at em et el
  refine ⟨s,r,md,tree,leaf,es,er,em,et,el,?_,?_,?_,?_⟩
  · rw [et]; exact Nat.mod_lt _ (by decide)
  · rw [el]; exact Nat.mod_lt _ (by decide)
  · unfold slh_dsa_gate_b.parallel_sign try_sign_parallel_with_context
    simp only [lift, bind_ok, Mono.try_u8, core.num.tryFromUScalar, ite_eq_left hn,
      slh_dsa_gate_b.core.result.Result.map_err, Aeneas.Std.core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch, opt_len, Bool.false_eq_true, ↓reduceIte,
      Mono.ha_as_slice, random_input, convert_block, core.result.Result.Insts.CoreOpsTry_traitTry.branch]
    erw [hs,bind_ok,hr,bind_ok,hd,bind_ok,hsp,bind_ok]
    simp only [Aeneas.Std.uncurry,fors_start,bind_ok,
      alloc.vec.Vec.Insts.CoreOpsDerefDeref.deref,alloc.vec.Vec.Insts.CoreOpsDerefDeref.deref_1,
      alloc.vec.VecJobGlobal.len,alloc.vec.VecJobOutputShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0Global.with_capacity,
      alloc.vec.Vec.Insts.RayonIterIntoParallelRefIterator.par_iter,
      rayon.iter.ParallelIterator.map.default,rayon.iter.IndexedParallelIterator.collect_into_vec.default]
    rfl
  · have hl : ¬255 < (bytes ctx).length := by simpa [bytes] using Nat.not_lt.mpr hc
    rw [Spec.Fips205.sign,ite_eq_right hl]
    change some (signInternal shake_128s (encodeSk (secret k)) msg (Split.bytes rnd)) = _
    rw [internal_bytes,er,em,et,el]
    rfl

end SlhParallel
