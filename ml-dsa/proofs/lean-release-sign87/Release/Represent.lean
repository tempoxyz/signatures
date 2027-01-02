import Release.Low

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open module_lattice.algebra MlDsaGateB.PolyAlg MlDsaGateB.SignCorrect
namespace MlRelease87.Represent
open Wire DecodeStrict KeyMath Carry
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

theorem bytes_fixed (bs : Bytes) (n : Usize) (h : bs.length = n.val) :
    ∃ a : Array U8 n, wire a = bs := by
  refine ⟨Array.from (bs.map fun b => (⟨b.toBitVec⟩ : U8)) (by rw [List.length_map];exact h),?_⟩
  rw [wire,Array.from_val,List.map_map]
  exact List.map_id bs

private theorem entries {α β : Type} [Inhabited α] (n : Usize) (v : _root_.Array α)
    (f : β → α) (p : β → Prop) (len : v.size = n.val)
    (h : ∀ i, i < n.val → ∃ b, p b ∧ f b = v[i]!) :
    ∃ a : Array β n, (∀ b ∈ a.val, p b) ∧ (a.val.map f).toArray = v := by
  have hs (i : Fin n.val) := h i.val i.isLt
  choose g hg using hs
  refine ⟨Array.from (List.ofFn g) (by rw [List.length_ofFn]),?_,?_⟩
  · rw [Array.from_val]
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (hg i).1
  · rw [Array.from_val]
    apply _root_.Array.ext (by simp [len])
    intro i _ hi
    rw [List.getElem_toArray,List.getElem_map,List.getElem_ofFn,← getElem!_pos v i hi]
    exact (hg _).2

private theorem poly (p : Spec.Ntt.Poly) (hp : Canon p) :
    ∃ x : Polynomial, canonicalPoly x ∧ residues x = p := by
  apply entries 256#usize p (fun x : U32 => x.val) (fun x => x.val < 8380417) hp.1
  intro i hi
  have lt : p[i]! < 8380417 := hp.2 i hi
  refine ⟨⟨BitVec.ofNat 32 p[i]!⟩,?_⟩
  change (BitVec.ofNat 32 p[i]!).toNat < 8380417 ∧ (BitVec.ofNat 32 p[i]!).toNat = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact ⟨lt,rfl⟩

theorem vector (n : Usize) (v : V) (hv : ValidAt n.val v) :
    ∃ x : Array Polynomial n, CanonicalVec x ∧ vectorView x = v :=
  entries n v residues canonicalPoly hv.1 (fun i hi => poly _ (hv.2 i hi))

theorem ntt (n : Usize) (v : V) (hv : v.size = n.val) :
    ∃ x : Array Polynomial n, CanonicalVec x ∧ vectorView x = v.map Spec.Ntt.ntt := by
  apply vector
  refine ⟨by simp [hv],?_⟩
  intro i hi
  rw [getElem!_map _ _ _ (by omega)]
  exact canon_ntt _

private theorem rej (fuel : Nat) (xof : Spec.Keccak.XofState) (acc p : Spec.Ntt.Poly)
    (hacc : ∀ x ∈ acc, x < Spec.Ntt.q)
    (h : rejNTTPolyLoop fuel xof acc = some p) : Canon p := by
  have done (a : Spec.Ntt.Poly) (ha : ∀ x ∈ a, x < Spec.Ntt.q) (hs : a.size = 256)
      (e : some a = some p) : Canon p := by
    rw [← Option.some.inj e]
    refine ⟨hs,?_⟩
    intro j hj
    rw [getElem!_pos a j (by omega)]
    exact ha _ (Array.getElem_mem _)
  induction fuel generalizing xof acc with
  | zero =>
    rw [rejNTTPolyLoop] at h
    split at h
    · exact done _ hacc (by assumption) h
    · cases h
  | succ n ih =>
    rw [rejNTTPolyLoop] at h
    split at h
    · exact done _ hacc (by assumption) h
    · dsimp only at h
      split at h
      · rename_i c ec
        have lc : c < Spec.Ntt.q := by
          unfold coeffFromThreeBytes at ec
          dsimp only at ec
          split at ec
          · cases ec;assumption
          · cases ec
        apply ih _ _ _ h
        intro v hv
        rcases Array.mem_push.mp hv with a|rfl
        · exact hacc _ a
        · exact lc
      · exact ih _ _ hacc h

private theorem collect {α : Type} (n : Nat) (P : α → Prop) (out : _root_.Array α)
    (step : Option (_root_.Array α) → Nat → Option (_root_.Array α))
    (h : (List.range n).foldl step (some #[]) = some out)
    (hn : ∀ k, step none k = none)
    (hs : ∀ a k b, step (some a) k = some b → ∃ x, P x ∧ b = a.push x) :
    out.size = n ∧ ∀ x ∈ out, P x := by
  have e := MlDsaGateB.Sampling.foldl_opt_inv step
    (fun i a => a.size = i ∧ ∀ x ∈ a, P x) hn (by
      intro i a k b ha hb
      obtain ⟨z,hz,rfl⟩ := hs a k b hb
      simp only [Array.size_push,ha.1,true_and]
      intro x hx
      rcases Array.mem_push.mp hx with hh|rfl
      · exact ha.2 _ hh
      · exact hz) (List.range n) 0 #[] out (by simp) h
  simpa using e

theorem matrix (rho : Bytes) (m : _root_.Array V) (hm : expandA mlDsa87 rho = some m) :
    ∃ a : ml_dsa.algebra.NttMatrix, CanonicalMat a ∧ matrixView a = m := by
  let row (r : Nat) (acc : Option V) (s : Nat) : Option V := match acc with
    | none => none
    | some cols => match rejNTTPoly rho r s with
      | none => none
      | some p => some (cols.push p)
  have rv (r : Nat) (v : V) (h : (List.range 7).foldl (row r) (some #[]) = some v) : ValidAt 7 v := by
    have good (s : Nat) (p : Spec.Ntt.Poly) (hp : rejNTTPoly rho r s = some p) : Canon p := by
      unfold rejNTTPoly at hp
      exact rej defaultSampleFuel (Spec.Keccak.XofState.initShake128 (rho ++ [UInt8.ofNat s, UInt8.ofNat r])) #[] p (by simp) hp
    have e := collect 7 Canon v (row r) h (by intro;rfl) (by
      intro a k b hb
      simp only [row] at hb
      split at hb
      · cases hb
      · rename_i p hp
        exact ⟨p,good k p hp,(Option.some.inj hb).symm⟩)
    refine ⟨e.1,?_⟩
    intro i hi
    rw [getElem!_pos v _ (by rw [e.1];exact hi)]
    exact e.2 _ (Array.getElem_mem _)
  unfold expandA at hm
  rw [show mlDsa87.k = 8 by rfl,show mlDsa87.l = 7 by rfl] at hm
  obtain ⟨lm,good⟩ := collect 8 (ValidAt 7) m _ hm (by intro;rfl) (by
    intro a k b hb
    dsimp only at hb
    split at hb
    · cases hb
    · rename_i v hv
      refine ⟨v,rv k v ?_,(Option.some.inj hb).symm⟩
      unfold row
      convert hv using 3)
  apply entries 8#usize m (fun b : module_lattice.maybe_box.MaybeBox => vectorView b.inner)
    (fun b => CanonicalVec b.inner) lm
  intro i hi
  have il : i < m.size := by rw [lm];exact hi
  rw [getElem!_pos m _ il]
  obtain ⟨v,hv,ev⟩ := vector 7#usize _ (good m[i] (Array.getElem_mem _))
  exact ⟨⟨v⟩,hv,ev⟩

end MlRelease87.Represent
