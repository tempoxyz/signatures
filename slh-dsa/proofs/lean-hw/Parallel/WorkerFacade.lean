import Parallel.SegmentedCaller

open Aeneas Aeneas.Std Result
namespace slhdsa.ParallelCaller.Sh
open ParallelFused.Slots
set_option linter.concreteInstances false
set_option maxHeartbeats 1800000

/-- Observations of the Rust worker are required only on normal return and
only on the digest, tree index and FORS address that the caller can produce. -/
def Observed {N : Usize} (p : params.Params) (w : Worker ShakeSeed)
    (call : Slice U8 → Array U8 N → Array U8 N → address.Adrs → Array U8 N → U64 → U32 →
      Option (alloc.vec.Vec U8) → Prop) : Prop :=
  ∀ md sk seed a r tree leaf decision, md.length=(Shake.params p).mdBytes →
    tree.val<2^(p.h.val-p.hp.val) → leaf.val<2^p.hp.val →
    adrsS a = {{Spec.Adrs.zero with tree:=tree.val}.setTypeAndClear Spec.FORS_TREE with keypair:=leaf.val} →
    w.run p md sk seed a r tree leaf=ok decision → call md sk seed a r tree leaf decision

/-- A normal execution of the actual signer agrees with an auxiliary worker
that declines unavailable executions. This supplies a total program only to
the previously checked caller specification. -/
@[instance_reducible] noncomputable def totalized (w : Worker ShakeSeed) : Worker ShakeSeed where
  run p md sk seed a r t l := by
    classical
    exact if existsRun : ∃ value, w.run p md sk seed a r t l=ok value then ok existsRun.choose else ok none

private theorem totalized_ok (w : Worker ShakeSeed) {N} (p md sk seed a r t l) (x : Option (alloc.vec.Vec U8))
    (returned : @Worker.run _ w N p md sk seed a r t l=ok x) : (totalized w).run p md sk seed a r t l=ok x := by
  classical
  have found : ∃ value,w.run p md sk seed a r t l=ok value := ⟨x,returned⟩
  change (if h : ∃ value, w.run p md sk seed a r t l=ok value then ok h.choose else ok none) = _
  rw [dite_eq_left found]
  exact found.choose_spec.symm.trans returned

private theorem totalized_miss (w : Worker ShakeSeed) {N} (p md sk seed a r t l)
    (missing : ¬ ∃ value,@Worker.run _ w N p md sk seed a r t l=ok value) :
    (totalized w).run p md sk seed a r t l=ok none := by
  classical
  change (if h : ∃ value, w.run p md sk seed a r t l=ok value then ok h.choose else ok none) = _
  rw [dite_eq_right missing]

def Agrees {T} (first second : Result T) := ∀ x,first=ok x → second=ok x

theorem agrees_bind {T U} {a b : Result T} {f g : T → Result U}
    (prefixOk : Agrees a b) (suffixOk : ∀ v,Agrees (f v) (g v)) : Agrees (a >>= f) (b >>= g) := by
  intro x ran
  cases orig : a with
  | ret v => simp [orig] at ran; rw [prefixOk v orig];simpa using suffixOk v x ran
  | vis e k => cases e with | fail err => simp [orig] at ran
  | div => simp [orig] at ran

theorem agrees_prefix {T U} (a : Result T) {f g : T → Result U} (suffixOk : ∀ v,Agrees (f v) (g v)) :
    Agrees (a >>= f) (a >>= g) := agrees_bind (fun _ => id) suffixOk

theorem signWith_agrees (fallback : Fallback) (w : Worker ShakeSeed) {N} (prf hash) (p : params.Params)
    (m sk : Slice U8) (rnd : Array U8 N) :
    Agrees (@signWith fallback w _ prf hash p m sk rnd) (@signWith fallback (totalized w) _ prf hash p m sk rnd) := by
  unfold signWith
  repeat' (apply agrees_prefix; intro)
  apply agrees_bind _ (fun _ _ => id)
  intro x read
  exact totalized_ok _ _ _ _ _ _ _ _ _ _ read

theorem canonical_domain (a : address.Adrs) (t : U64) (l : U32)
    (changed : adrsS a={{Spec.Adrs.zero with tree:=t.val}.setTypeAndClear Spec.FORS_TREE with keypair:=l.val}) :
    a.typ=address.FORS_TREE ∧ a.word2=0#u32 ∧ a.word3=0#u32 := by
  have tag := congrArg Spec.Adrs.typ changed
  have second := congrArg Spec.Adrs.word2 changed
  have third := congrArg Spec.Adrs.word3 changed
  exact ⟨UScalar.eq_of_val_eq (by simpa [adrsS,Spec.Adrs.setTypeAndClear,Spec.FORS_TREE,address.FORS_TREE] using tag),UScalar.eq_of_val_eq second,UScalar.eq_of_val_eq third⟩

/-- A nonreturning worker is compatible with this theorem. The execution
relation for returned worker values determines the caller's successful bytes. -/
theorem normal_caller {N : Usize} (p : params.Params) (hp : PN p N) (w : Worker ShakeSeed)
    (call : Slice U8 → Array U8 N → Array U8 N → address.Adrs → Array U8 N → U64 → U32 →
      Option (alloc.vec.Vec U8) → Prop) (physical : Observed p w call)
    (success : ∀ md sk seed a r t l sig, md.length=(Shake.params p).mdBytes →
      l.val<2^p.hp.val → (a.typ=address.FORS_TREE ∧ a.word2=0#u32 ∧ a.word3=0#u32) →
      call md sk seed a r t l (some sig) →
      let P := Shake.params p
      let f := Spec.forsSign P (bytes md.val) (bytes sk.val) (bytes seed.val) (adrsS a)
      bytes sig.val=bytes r.val++f++Spec.htSign P
        (Spec.forsPkFromSig P f (bytes md.val) (bytes seed.val) (adrsS a)) (bytes sk.val) (bytes seed.val) t.val l.val)
    {T : Type} (run : Worker ShakeSeed → Result T) (P : T → Prop)
    (preserves : Agrees (run w) (run (totalized w)))
    (certified : ∀ v : Worker ShakeSeed, WorkerCorrect v (N:=N) p (Shake.params p)
      (fun seed => bytes seed.val) (fun _ => True) → run v ⦃ out => P out ⦄)
    {out} (returned : run w=ok out) : P out := by
  have checked : WorkerCorrect (totalized w) (N:=N) p (Shake.params p) (fun s => bytes s.val) (fun _ => True) := by
    intro md key seed a r t l _ size treeBound leafBound adr
    classical
    by_cases found : ∃ x, w.run p md key seed a r t l=ok x
    · rw [totalized_ok w _ _ _ _ _ _ _ _ _ found.choose_spec]
      cases answer : found.choose with
      | none => simp
      | some sig =>
        have read := found.choose_spec.trans (congrArg ok answer)
        have valid : (Shake.params p).Valid := by
          obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := hp.valid;constructor <;> assumption
        have src := physical md key seed a r t l _ size treeBound leafBound adr read
        have value := success md key seed a r t l sig size leafBound (canonical_domain a t l adr) src
        obtain ⟨s,actual,bytesEq⟩ := constructed (Shake.params p) valid (bytes md.val) (bytes key.val)
          (bytes seed.val) (adrsS a) (bytes r.val) t.val l.val 1 leafBound (by decide)
        simp only [WP.spec_ok]
        exact (bytesEq.trans value.symm) ▸ actual
    · rw [totalized_miss w _ _ _ _ _ _ _ _ found];simp
  obtain ⟨v,run,verified⟩ := spec_imp_exists (certified _ checked)
  exact Result.ok_injective (run.symm.trans (preserves _ returned)) ▸ verified

end slhdsa.ParallelCaller.Sh

namespace slhdsa.ParallelCaller.Sh
open Aeneas Aeneas.Std Result
set_option linter.concreteInstances false

/-- The public Algorithm 22 wrapper in ShakeoptSeg, with its two signer calls
as parameters. The empty-message path materializes the prefixed message. -/
def pureRequest (m ctx : Slice U8) (internal : Slice U8 → Result (alloc.vec.Vec U8))
    (segmented : Result (alloc.vec.Vec U8)) : Result (Option (alloc.vec.Vec U8)) := do
  if Slice.len ctx > 255#usize then ok none
  else
    let empty ← core.slice.Slice.is_empty m
    if empty then
      let framed ← ShakeoptSeg.shake.slh.with_context m ctx
      let sig ← internal framed.deref
      ok (some sig)
    else
      let sig ← segmented
      ok (some sig)

theorem pureRequest_source {N} (p : params.Params) (m ctx sk : Slice U8) (r : Array U8 N) :
    pureRequest m ctx (fun framed => ShakeoptSeg.shake.slh.slh_sign_internal p framed sk r)
      (ShakeoptSeg.shake.slh.shake_sign_ctx p m ctx sk r) = ShakeoptSeg.shake.slh.slh_sign p m ctx sk r := rfl

theorem same_bytes {xs ys : alloc.vec.Vec U8} (same : bytes xs.val=bytes ys.val) : xs=ys :=
  alloc.vec.Vec.ext _ _ (ht_bytes_injective same)

theorem pureRequest_normal {N} (p : params.Params) (pn : PN p N) (m ctx sk : Slice U8) (rnd : Array U8 N)
    (ks : sk.length=4*N.val) (internal : Slice U8 → Result (alloc.vec.Vec U8)) (segmented : Result (alloc.vec.Vec U8))
    (body : ∀ frame sig, internal frame=ok sig → bytes sig.val=
      Spec.slhSignInternal (Shake.params p) (bytes frame.val) (bytes sk.val) (bytes rnd.val))
    (ctxBody : ctx.length≤255 → ∀ sig, segmented=ok sig → bytes sig.val=
      Spec.slhSignInternal (Shake.params p) (Spec.withContext (bytes m.val) (bytes ctx.val)) (bytes sk.val) (bytes rnd.val))
    {out} (returned : pureRequest m ctx internal segmented=ok out) :
    out.map (fun s => bytes s.val)=Spec.slhSign (Shake.params p) (bytes m.val) (bytes ctx.val) (bytes sk.val) (bytes rnd.val) := by
  have agree : Agrees (pureRequest m ctx internal segmented) (ShakeoptSeg.shake.slh.slh_sign p m ctx sk rnd) := by
    rw [←pureRequest_source]
    unfold pureRequest
    split
    · exact fun _ => id
    · rename_i live
      have hc : ctx.length≤255 := by scalar_tac
      apply agrees_prefix; intro b
      split
      · apply agrees_prefix; intro fr
        apply agrees_bind _ (fun _ _ => id)
        intro sig ran
        obtain ⟨original,exec,post,_⟩ := spec_imp_exists (Shake.slh_sign_internal_all_lengths p pn fr.deref sk rnd ks)
        exact same_bytes ((body _ _ ran).trans post.symm) ▸ exec
      · apply agrees_bind _ (fun _ _ => id)
        intro sig ran
        obtain ⟨original,exec,post,_⟩ := spec_imp_exists (Shakeopt.Segmented.shake_sign_ctx_spec p pn m ctx sk rnd ks hc)
        exact same_bytes ((ctxBody hc _ ran).trans post.symm) ▸ exec
  obtain ⟨actual,ran,post⟩ := spec_imp_exists (Shakeopt.Segmented.slh_sign_spec p pn m ctx sk rnd ks)
  exact Result.ok_injective (ran.symm.trans (agree _ returned)) ▸ post

end slhdsa.ParallelCaller.Sh
