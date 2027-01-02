import Release.BatchLoop
import Release.CachedVerify

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
namespace MlRelease
open Wire

namespace Batch

def fips (ctx : Slice U8) (x : Item) : Bool :=
  verify mlDsa87 (wire x.1) (bytes x.2.1) (bytes ctx) (wire x.2.2)

noncomputable def single (ctx : Slice U8) (x : Item) : Result Bool :=
  verify87 x.1 x.2.1 ctx x.2.2

/-- The bounded reference samplers must return values only for items
which reach them. Overlong contexts dispatch no verification calls. -/
def Complete (xs : List Item) (ctx : Slice U8) : Prop :=
  ctx.val.length ≤ 255 → ∀ x ∈ xs, SamplesComplete (wire x.1) (wire x.2.2)

theorem singles (xs : List Item) (ctx : Slice U8) (h : Complete xs ctx) :
    xs.mapM (single ctx) = ok (xs.map (fips ctx)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have he : single ctx x = ok (fips ctx x) := by
      by_cases hc : 255 < ctx.val.length
      · exact verify_overlong _ _ _ _ hc
      exact verify87_of_samples _ _ _ _ (h (by omega) x List.mem_cons_self)
    have tail : Complete xs ctx := fun hc y hy => h hc y (List.mem_cons_of_mem _ hy)
    rw [List.mapM_cons,he,bind_tc_ok,ih tail,bind_tc_ok]
    rfl

end Batch

/-- Full buffer equality for the extracted ML-DSA-87 batch entry point,
including mixed decisions and arbitrary initial output contents. -/
theorem batch_refines_fips204 (xs : Slice Batch.Item) (ctx : Slice U8) (init : Slice Bool)
    (hlen : init.val.length = xs.val.length) (h : Batch.Complete xs.val ctx) :
    batch87 xs ctx init = ok (Slice.from (xs.val.map (Batch.fips ctx)) (by simp)) := by
  obtain ⟨out,hout,eq⟩ := Batch.portable_batch xs ctx init hlen (Batch.fips ctx)
    (fun hc x hx => cached_verify_of_samples _ _ _ _ hc (h hc x hx))
    (fun hc x => by simp [Batch.fips,verify,bytes,hc])
  rw [hout]
  exact congrArg Result.ok (Slice.ext _ _ (by rw [Slice.from_val];exact eq))

theorem batch_item_refines_fips204 (xs : Slice Batch.Item) (ctx : Slice U8) (init : Slice Bool)
    (hlen : init.val.length = xs.val.length) (h : Batch.Complete xs.val ctx)
    (i : Nat) (hi : i < xs.val.length) :
    (do let ys ← batch87 xs ctx init; ok ys.val[i]?) = ok (some (Batch.fips ctx xs.val[i])) := by
  rw [batch_refines_fips204 xs ctx init hlen h,bind_ok,Slice.from_val,List.getElem?_map,
    List.getElem?_eq_getElem hi]
  rfl

/-- The right side runs the separate cold single-verification root in
input order, retaining the outer result monad. -/
theorem batch_eq_single (xs : Slice Batch.Item) (ctx : Slice U8) (init : Slice Bool)
    (hlen : init.val.length = xs.val.length) (h : Batch.Complete xs.val ctx) :
    (do let ys ← batch87 xs ctx init; ok ys.val) = xs.val.mapM (Batch.single ctx) := by
  rw [batch_refines_fips204 xs ctx init hlen h,bind_ok,Slice.from_val,Batch.singles _ _ h]

theorem batch_accepts (xs : Slice Batch.Item) (ctx : Slice U8) (init : Slice Bool)
    (hlen : init.val.length = xs.val.length) (h : ∀ x ∈ xs.val, Batch.fips ctx x = true) :
    batch87 xs ctx init = ok (Slice.from (List.replicate xs.val.length true) (by simp)) := by
  have hs : Batch.Complete xs.val ctx := fun _ x hx => samples_of_acceptance _ _ _ _ (h x hx)
  rw [batch_refines_fips204 xs ctx init hlen hs]
  apply congrArg Result.ok
  apply Slice.ext
  rw [Slice.from_val,Slice.from_val]
  exact (List.map_congr_left h).trans (by simp)

end MlRelease
