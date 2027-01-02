import Release.ForestJob
import Release.Coordinates
import Release.FillTable

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.parallel_sign
open SlhSignRelease SlhSignRelease.Direct SlhSignRelease.Sponge
namespace SlhParallel
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

abbrev Tasks := Buf Job
abbrev Outputs := List JobOutput
abbrev Cursor := core.slice.iter.Iter JobOutput

def rest (it : Cursor) := it.slice.val.drop it.i

theorem pop (it : Cursor) (x : JobOutput) (xs : Outputs) (h : rest it = x :: xs) :
    ∃ it', core.slice.iter.IteratorSliceIter.next it = ok (some x,it') ∧ rest it' = xs := by
  obtain ⟨s,i⟩ := it
  change s.val.drop i = _ at h
  have lt : i < s.val.length := by
    have hl := congrArg List.length h
    rw [List.length_drop,List.length_cons] at hl;omega
  rw [List.drop_eq_getElem_cons lt,List.cons.injEq] at h
  exact ⟨⟨s,i+1⟩,by rw [iter_next _ _ lt,h.1],h.2⟩

def Writes (f : Job → Result JobOutput) (u v : Tasks) (xs : Outputs) : Prop :=
  ∃ jobs, v.val = u.val ++ jobs ∧ List.Forall₂ (fun j r => f j = ok r) jobs xs

theorem Writes.empty (f : Job → Result JobOutput) (v : Tasks) : Writes f v v [] :=
  ⟨[],by simp,.nil⟩

theorem append_rel {α β : Type} {r : α → β → Prop} {a b : List α} {x y : List β}
    (h : List.Forall₂ r a x) (g : List.Forall₂ r b y) : List.Forall₂ r (a ++ b) (x ++ y) := by
  induction h with
  | nil => exact g
  | cons e _ ih => exact .cons e ih

theorem Writes.join {f : Job → Result JobOutput} {u v w : Tasks} {xs ys : Outputs}
    (h : Writes f u v xs) (k : Writes f v w ys) : Writes f u w (xs ++ ys) := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨b,hb,eb⟩ := k
  exact ⟨a ++ b,by rw [hb,ha,List.append_assoc],append_rel ea eb⟩

theorem append_job (f : Job → Result JobOutput) (v : Tasks) (h : v.val.length ≤ 256)
    (j : Job) (x : JobOutput) (hx : f j = ok x) :
    ∃ w, alloc.vec.VecJobGlobal.push v j = ok w ∧
      w.val.length = v.val.length+1 ∧ Writes f v w [x] := by
  obtain ⟨w,hw,ew⟩ := success (Aeneas.Std.alloc.vec.Vec.push_spec v j (by scalar_tac))
  exact ⟨w,hw,by simp [ew],⟨[j],ew,.cons hx .nil⟩⟩

theorem clone_row (x : Fors.Row) : slh_dsa.fors.ForsMTSig.Insts.CoreCloneClone.clone x = ok x := by
  have h : Mono.ha_clone x.auth = ok x.auth := by
    have e : (Mono.MonoClone.clone : Node → Result Node) = fun x => ok x :=
      funext Batch.ha_clone_u8
    change (do let r ← Mono.cloneListLen Mono.MonoClone.clone x.auth.val
               ok (Array.from r.val (r.property.trans x.auth.property))) = ok x.auth
    rw [e,Batch.cloneListLen_id];simp
  rw [slh_dsa.fors.ForsMTSig.Insts.CoreCloneClone.clone,Batch.ha_clone_u8,bind_ok,h,bind_ok]

def forestPrefix (sk : Node) (pk : Bytes) (a : Fors.Tree) (ds : Fors.Indices) (n : Nat) (v : Fors.Forest) :=
  ∀ i (hi : i < 14), i < n →
    Fors.encoded (Fors.get v i hi) = Fors.target sk pk a i (Fors.get ds i hi).val

theorem forest_stream (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (a : Fors.Tree) (ha : a.layer_adrs.val = 0#u32) (ds : Fors.Indices)
    (hd : ∀ i, ∀ hi : i < 14, (Fors.get ds i hi).val < 4096)
    (n : Nat) (j : U32) (i : Usize) (hj : j.val + n = 14) (hi : i.val = j.val)
    (v : Tasks) (hv : v.val.length = j.val) :
    ∃ w xs, build_jobs_loop0 ⟨j,14#u32⟩ ds v = ok w ∧ w.val.length = 14 ∧
      Writes (run_job s sk a) v w xs ∧
      ∀ it tail init, rest it = xs ++ tail → forestPrefix sk pk a ds j.val init →
        ∃ fs it', collect_fors_loop ⟨i,14#usize⟩ it init = ok (.Ok fs,it') ∧
          rest it' = tail ∧ forestPrefix sk pk a ds 14 fs := by
  induction n generalizing j i v with
  | zero =>
    have he : j.val = 14 := by omega
    refine ⟨v,[],?_,by omega,Writes.empty _ _,?_⟩
    · rw [build_jobs_loop0,loop.eq_1];dsimp only
      rw [build_jobs_loop0.body,Mono.range_next_u32,
        ite_eq_right (show ¬ j < 14#u32 by change ¬ j.val < 14;omega),bind_pair,bind_ok]
    · intro it tail init h hp
      refine ⟨init,it,?_,h,by rw [← he];exact hp⟩
      rw [collect_fors_loop,loop.eq_1];dsimp only
      rw [collect_fors_loop.body,Wire.range_next_ge _ _ (by simp;omega),bind_pair,bind_ok]
  | succ n ih =>
    have lt : j.val < 14 := by omega
    obtain ⟨k,hk,ek,_⟩ := Fors.range32 j 14#u32 lt
    obtain ⟨l,hl,el⟩ := Wire.range_next_lt i 14#usize (by simp;omega)
    let d := Fors.get ds j.val lt
    obtain ⟨mt,hm,em⟩ := forest_job s sk pk hs a ha j lt d (hd _ _)
    obtain ⟨u,hu,eu,ju⟩ := append_job (run_job s sk a) v (by omega) _ _ hm
    obtain ⟨w,xs,hw,ew,jw,cw⟩ := ih k l (by omega) (by omega) u (by omega)
    refine ⟨w, .ForsTree mt :: xs,?_,ew,ju.join jw,?_⟩
    · unfold build_jobs_loop0 at hw ⊢
      rw [loop.eq_1];dsimp only
      rw [build_jobs_loop0.body,hk,bind_pair];dsimp only
      erw [lift,bind_ok,Fors.read ds j lt,bind_ok,hu,bind_ok,bind_ok]
      exact hw
    · intro it tail init hit hp
      obtain ⟨it1,h1,e1⟩ := pop it (.ForsTree mt) (xs ++ tail) hit
      have hp' : forestPrefix sk pk a ds k.val (init.set i mt) := by
        intro q hq bq
        rw [Chains.update]
        split
        · have he : q = j.val := by omega
          cases he; exact em
        · exact hp q hq (by omega)
      obtain ⟨fs,it',hf,ef,pf⟩ := cw it1 tail _ e1 hp'
      refine ⟨fs,it',?_,ef,pf⟩
      unfold collect_fors_loop at hf ⊢
      rw [loop.eq_1];dsimp only
      rw [collect_fors_loop.body,hl,bind_pair];dsimp only
      erw [h1,bind_pair];dsimp only
      erw [clone_row,bind_ok,Chains.edit init i (by simp;omega),bind_pair,bind_ok]
      exact hf

end SlhParallel
