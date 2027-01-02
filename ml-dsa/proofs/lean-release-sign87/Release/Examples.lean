import Release.Composition
import Release.Represent
import Release.Witness

open Spec.Fips204 Spec.Ntt Spec.Keccak
open MlDsaGateB.SignCorrect MlDsaGateB.PolyAlg MlDsaGateB.Sampling
namespace MlRelease87.Signing
open Carry
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

/-- Decode a reference key from Algorithm 6. The round-trip argument uses
the canonical Gate B codec and sampling lemmas. -/
private theorem generated_parts (xi pk sk : Bytes)
    (hkg : keyGenInternal mlDsa87 xi = some (pk,sk)) :
    ∃ rho key tr s1 s2 t0 a, decodeSk mlDsa87 sk = some (rho,key,tr,s1,s2,t0) ∧
      expandA mlDsa87 rho = some a ∧ rho.length = 32 ∧ key.length = 32 ∧
      tr.length = 64 ∧ ValidAt 7 s1 ∧ Valid s2 ∧ Valid t0 ∧ SmallSecret s2 := by
  let p := mlDsa87
  have hp : Shipped p := .inr (.inr rfl)
  change keyGenInternal p xi = _ at hkg
  obtain ⟨heta, -, -, -, -, -, -, -, -⟩ := shipped_facts p hp
  unfold keyGenInternal at hkg
  dsimp only at hkg
  split at hkg
  · rename_i aHat s1 s2 hA hS
    simp only [Option.some.injEq, Prod.mk.injEq] at hkg
    obtain ⟨hpk, hsk⟩ := hkg
    obtain ⟨hs1, hs2, hs1e, hs2e⟩ := expandS_inv p heta _ s1 s2 hS
    have hseeds := shake256_length (xi ++ [UInt8.ofNat p.k, UInt8.ofNat p.l]) 128
    have hrho : (slice (shake256 (xi ++ [UInt8.ofNat p.k, UInt8.ofNat p.l]) 128) 0 32).length = 32 :=
      slice_length _ _ _ (by omega)
    have hkey : (slice (shake256 (xi ++ [UInt8.ofNat p.k, UInt8.ofNat p.l]) 128) 96 32).length = 32 :=
      slice_length _ _ _ (by omega)
    generalize hrhoD : slice (shake256 (xi ++ [UInt8.ofNat p.k, UInt8.ofNat p.l]) 128) 0 32 = rho
      at hrho hA hpk hsk
    generalize hkeyD : slice (shake256 (xi ++ [UInt8.ofNat p.k, UInt8.ofNat p.l]) 128) 96 32 = key
      at hkey hsk
    generalize ht : (Array.ofFn (n := p.k) fun i =>
        polyAdd (matVecInv p aHat (s1.map ntt))[i.val]! s2[i.val]!) = t at hpk hsk
    have htk : t.size = p.k := by rw [← ht]; simp
    have htc : ∀ i, i < p.k → Canon t[i]! := by
      intro i hi; rw [← ht, getElem!_ofFn _ _ i hi]; exact canon_polyAdd _ _
    have ht0 : ∀ i, i < p.k → (power2RoundVec t).2[i]! =
        t[i]!.map fun c => intToModQ (Spec.Rounding.power2Round c).2 := by
      intro i hi; exact getElem!_map _ t i (by omega)
    have hdec := MlDsaGateB.Codec.decodeSk_encodeSk p hp rho key (shake256 pk 64) s1 s2 (power2RoundVec t).2
      hrho hkey (shake256_length _ _) hs1 hs2 (by simp [power2RoundVec, htk])
      (fun i hi => (hs1e i hi).1) (fun i hi => (hs2e i hi).1)
      (fun i hi => by rw [ht0 i hi]; simp [(htc i hi).1])
      (fun i j hi hj => ((hs1e i hi).2 j (by rw [(hs1e i hi).1]; exact hj)).1)
      (fun i j hi hj => ((hs2e i hi).2 j (by rw [(hs2e i hi).1]; exact hj)).1)
      (fun i j hi hj => by
        rw [ht0 i hi, getElem!_map _ _ j (by rw [(htc i hi).1]; exact hj)]; exact intToModQ_lt _)
      (fun i j hi hj => ((hs1e i hi).2 j (by rw [(hs1e i hi).1]; exact hj)).2)
      (fun i j hi hj => ((hs2e i hi).2 j (by rw [(hs2e i hi).1]; exact hj)).2)
      (fun i j hi hj => by
        rw [ht0 i hi, getElem!_map _ _ j (by rw [(htc i hi).1]; exact hj)]
        have hb := Spec.Rounding.power2Round_r0_bounds (t[i]!)[j]!
        simp only [Spec.Rounding.halfTwoPowD] at hb
        rw [centeredModQ_intToModQ _ (by rw [q_eq]; omega)]
        omega)
    rw [← hpk] at hdec
    rw [hsk] at hdec
    refine ⟨rho,key,_,s1,s2,_,aHat,hdec,hA,hrho,hkey,shake256_length _ _,⟨hs1,?_⟩,⟨hs2,?_⟩,
      ⟨?_,?_⟩,hs2,hs2e⟩
    · intro i hi
      exact ⟨(hs1e i hi).1,fun j hj => ((hs1e i hi).2 j (by rw [(hs1e i hi).1];exact hj)).1⟩
    · intro i hi
      exact ⟨(hs2e i hi).1,fun j hj => ((hs2e i hi).2 j (by rw [(hs2e i hi).1];exact hj)).1⟩
    · simp [power2RoundVec,htk];rfl
    · intro i hi
      rw [ht0 i hi]
      refine ⟨by simp [(htc i hi).1],?_⟩
      intro j hj
      rw [getElem!_map _ _ j (by rw [(htc i hi).1];exact hj)]
      exact intToModQ_lt _
  · cases hkg

open Aeneas Aeneas.Std Result ml_dsa_gate_a ml_dsa.signing
open DecodeStrict KeyMath Wire

/-- A matching, canonical expanded-key input exists for every successful
reference key generation. No assumption about a Rust key constructor. -/
theorem generated_key (xi pk raw : Bytes)
    (hkg : keyGenInternal mlDsa87 xi = some (pk,raw)) :
    ∃ sk : ExpandedSigningKey, KeyMatches sk raw ∧ ValidKey sk := by
  obtain ⟨rho,key,tr,s1,s2,t0,a,dec,mat,lr,lk,lt,v1,v2,vt,small⟩ := generated_parts xi pk raw hkg
  obtain ⟨r,er⟩ := Represent.bytes_fixed rho 32#usize lr
  obtain ⟨k,ek⟩ := Represent.bytes_fixed key 32#usize lk
  obtain ⟨t,et⟩ := Represent.bytes_fixed tr 64#usize lt
  obtain ⟨x,_,ex⟩ := Represent.vector 7#usize s1 v1
  obtain ⟨y,_,ey⟩ := Represent.vector 8#usize s2 v2
  obtain ⟨z,_,ez⟩ := Represent.vector 8#usize t0 vt
  obtain ⟨xh,cx,fx⟩ := Represent.ntt 7#usize s1 v1.1
  obtain ⟨yh,cy,fy⟩ := Represent.ntt 8#usize s2 v2.1
  obtain ⟨zh,cz,fz⟩ := Represent.ntt 8#usize t0 vt.1
  obtain ⟨m,cm,em⟩ := Represent.matrix rho a mat
  refine ⟨⟨r,k,t,x,y,z,xh,yh,zh,m⟩,?_,?_⟩
  · simp only [KeyMatches,er,ek,et,ex,ey,ez,fx,fy,fz,em,dec,mat,and_self]
  · exact ⟨cm,cx,cy,cz,ey.symm ▸ small,by dsimp only;rw [fy,ey]⟩

open TestVector

def exampleMessage := (Array.make 3#usize [0#u8,0#u8,1#u8]).to_slice
def exampleRnd := Array.repeat 32#usize 0#u8

/-- The extracted root, both reference signing APIs and reference verification
on one deterministic, kernel-checked, first-attempt vector. -/
theorem sign_example :
    ∃ pk raw sk out, keyGenInternal mlDsa87 zeros = some (pk,raw) ∧
      KeyMatches sk raw ∧ ValidKey sk ∧ sign87 sk exampleMessage exampleRnd = ok out ∧
      signInternal mlDsa87 raw [0,0,1] zeros 1 = some (wire out) ∧
      sign mlDsa87 raw [1] [] zeros 1 = some (wire out) ∧
      verifyInternal mlDsa87 pk [0,0,1] (wire out) = true := by
  obtain ⟨pk,raw,sig,hkg,hs,hf⟩ := reference_example
  obtain ⟨sk,hk,hv⟩ := generated_key _ _ _ hkg
  have em : bytes exampleMessage = [0,0,1] := rfl
  have er : wire exampleRnd = zeros := by
    rw [wire,exampleRnd,Array.repeat_val,List.map_replicate];rfl
  obtain ⟨out,ho,eq⟩ := first_attempt sk raw exampleMessage exampleRnd sig hk hv
    (by rw [em,er];exact hs)
  rw [← eq] at hs hf
  exact ⟨pk,raw,sk,out,hkg,hk,hv,ho,hs,hf,sign_correct_mlDsa87 _ _ _ _ _ _ _ hkg hs⟩

end MlRelease87.Signing
