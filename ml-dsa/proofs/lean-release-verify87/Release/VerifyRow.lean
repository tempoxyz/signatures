import Release.Vector
import Release.Expand
import Release.T1
import Release.Pack
import Release.Compare

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open module_lattice.algebra ml_dsa.verifying.VerifyingKeyMlDsa87
namespace MlRelease.VerifyRow
open Wire DecodeStrict Sponge

set_option maxHeartbeats 1100000
set_option maxRecDepth 4000

abbrev Packets := Slice (Array U8 320#usize)
abbrev Cursor := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Array U8 320#usize))
abbrev Scratch := Array U8 192#usize
def cursor (parts : Packets) (i : Usize) : Cursor := ⟨⟨parts,i.val⟩,i⟩

def scaled (pk : PublicKey) (i : Nat) :=
  pk.t1[i]!.map fun coeff => coeff * Spec.Rounding.twoPowD % Spec.Ntt.q

def approx (row z : _root_.Array Spec.Ntt.Poly) (c t : Spec.Ntt.Poly) :=
  let az := (List.range mlDsa87.l).foldl (fun acc j =>
    Spec.Ntt.polyAdd acc (Spec.Ntt.multiplyNTTs row[j]! z[j]!)) Spec.Ntt.zeroPoly
  Spec.Ntt.invNtt (Spec.Ntt.polySub az (Spec.Ntt.multiplyNTTs c (Spec.Ntt.ntt t)))

def high (h : _root_.Array Bool) (w : Spec.Ntt.Poly) :=
  _root_.Array.ofFn (n := 256) fun j =>
    Spec.Rounding.useHint h[j.val]! w[j.val]! mlDsa87.gamma2

def w1 (pk : PublicKey) (m : Matrix.Ref) (z : _root_.Array Spec.Ntt.Poly)
    (c : Spec.Ntt.Poly) (hs : _root_.Array (_root_.Array Bool)) :=
  _root_.Array.ofFn (n := mlDsa87.k) fun i =>
    high hs[i.val]! (approx m[i.val]! z c (scaled pk i.val))

def encoded (ws : _root_.Array (_root_.Array Nat)) (i : Nat) := encodeW1Poly mlDsa87.w1Bits ws[i]!

def matrixView (rows : Matrix.Mat) := (rows.val.map vectorView).toArray

structure Inputs (ys : Bytes) (pk : PublicKey) (rows : Matrix.Mat) (z : NttVector)
    (c : NttPolynomial) : Prop where
  key : ∀ i, i < 8 → ∀ enc : Slice U8, bytes enc = (ys.drop (32+320*i)).take 320 →
    ∀ out, ∃ r, ml_dsa.encode.decode_t1_poly enc out = ok r ∧ canonicalPoly r ∧ residues r = scaled pk i
  matrix : ∀ row ∈ rows.val, CanonicalVec row
  vec : CanonicalVec z
  challenge : canonicalPoly c

private theorem hint (h : ml_dsa.hint.Hint) (i : Usize) (hi : i.val < 8)
    (p : Polynomial) (hp : canonicalPoly p) (buf : Scratch) :
    ∃ dst put out, Mono.array_index_mut_range_to buf ⟨128#usize⟩ = ok (dst,put) ∧
      ml_dsa.hint.HintMlDsa87.use_hint_and_encode_w1 h i p dst = ok out ∧
      bytes out = encodeW1Poly mlDsa87.w1Bits (high (rowsView h.inner.val)[i.val]! (residues p)) := by
  obtain ⟨dst,put,hd,ld⟩ : ∃ dst put, Mono.array_index_mut_range_to buf ⟨128#usize⟩ = ok (dst,put) ∧
      dst.val.length = 128 := by
    unfold Mono.array_index_mut_range_to Mono.slice_index_mut_range_to
      core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
    simp [Array.to_slice_mut,List.slice]
  let row := Matrix.atIndex h.inner i.val hi
  obtain ⟨out,ho,eo⟩ := hint_encode_refines row p dst hp ld
  refine ⟨dst,put,out,hd,?_,eo.trans ?_⟩
  · rw [ml_dsa.hint.HintMlDsa87.use_hint_and_encode_w1,
      module_lattice.maybe_box.MaybeBox_4.Insts.CoreOpsDerefDeref.deref,bind_ok,
      ha_index_ok h.inner i hi,bind_ok];exact ho
  · apply congrArg (encodeW1Poly _)
    have hr : (rowsView h.inner.val)[i.val]! = row.val.toArray := by
      rw [getElem!_pos _ _ (by simp [rowsView,hi])];simp [rowsView,row,Matrix.atIndex]
    rw [hr,high]
    congr 1
    funext j
    rw [getElem!_pos row.val.toArray j.val (by simp),getElem!_pos (residues p) j.val
      (by simp [residues])]
    simp only [residues,List.getElem_toArray,List.getElem_map]

private theorem row_value (rows : Matrix.Mat) (z : NttVector) (c d : NttPolynomial)
    (i : Usize) (hi : i.val < 8) (pk : PublicKey)
    (ed : residues d = Spec.Ntt.ntt (scaled pk i.val)) :
    Spec.Ntt.invNtt (Spec.Ntt.polySub
      (Wide.dot (Matrix.atIndex rows i.val hi).to_slice z.to_slice mlDsa87.l)
      (Spec.Ntt.multiplyNTTs (residues c) (residues d))) =
      approx (matrixView rows)[i.val]! (vectorView z) (residues c) (scaled pk i.val) := by
  have hr : (matrixView rows)[i.val]! = vectorView (Matrix.atIndex rows i.val hi) := by
    rw [getElem!_pos _ _ (by simp [matrixView,hi])];simp [matrixView,Matrix.atIndex]
  have e (r : NttVector) : Wide.view r.to_slice = vectorView r := by
    rw [Wide.view,Array.val_to_slice];rfl
  rw [hr,ed,Wide.dot,e,e]; rfl

def rowsW (pk : PublicKey) (rows : Matrix.Mat) (z : NttVector) (c : NttPolynomial)
    (h : ml_dsa.hint.Hint) := w1 pk (matrixView rows) (vectorView z) (residues c) (rowsView h.inner.val)

theorem step (ys : Bytes) (pk : PublicKey) (rows : Matrix.Mat) (z : NttVector) (c : NttPolynomial)
    (inputs : Inputs ys pk rows z c) (h : ml_dsa.hint.Hint) (t d w : Polynomial)
    (s : shake.Shake) (hs : s.cursor.pos.val < 136) (buf : Scratch) (parts : Packets)
    (i k : Usize) (hi : i.val < 8) (x : Array U8 320#usize)
    (hx : wire x = (ys.drop (32+320*i.val)).take 320)
    (hn : Mono.enumerate_next (cursor parts i) = ok (some (i,x),cursor parts k)) :
    ∃ t' d' w' s' buf',
      verify_encoded_with_context_loop.body h rows 128#usize c z t d w s buf (cursor parts i) =
        ok (.cont (z,t',d',w',s',buf',cursor parts k)) ∧ s'.cursor.pos.val < 136 ∧
      cursorState s' = (encoded (rowsW pk rows z c h) i.val).foldl (Spec.Keccak.absorbByte 136)
        (cursorState s) := by
  obtain ⟨t',ht,ct,et⟩ := inputs.key i.val hi x.to_slice (by rw [bytes,Array.val_to_slice];exact hx) t
  obtain ⟨d',hd,cd,ed⟩ := forward_into_refines t' d ct
  let row := Matrix.atIndex rows i.val hi
  have cr : CanonicalVec row := inputs.matrix _ (List.getElem_mem _)
  obtain ⟨w',hw,cw,ew⟩ := row_refines row.to_slice z.to_slice c d' w
    (by rw [Array.val_to_slice,row.property];rfl) (by rw [Array.val_to_slice,z.property];rfl)
    (by rw [Array.val_to_slice];exact cr) (by rw [Array.val_to_slice];exact inputs.vec)
    inputs.challenge cd
  obtain ⟨dst,put,out,hbuf,hout,eout⟩ := hint h i hi w' cw buf
  obtain ⟨s',hu,ls,eu⟩ := update_refines s out hs
  refine ⟨t',d',w',s',put out,?_,ls,?_⟩
  · rw [verify_encoded_with_context_loop.body,hn,bind_pair]
    simp only [lift,bind_ok,Mono.identity_mut,Mono.ha_as_slice]
    apply bind_step ht
    apply bind_step hd
    apply bind_step (ha_index_ok rows i hi)
    apply bind_step hw
    apply bind_step hbuf
    apply bind_step hout
    apply bind_step hu; rfl
  · have er := row_value rows z c d' i hi pk (ed.trans (congrArg Spec.Ntt.ntt et))
    have e : bytes out = encoded (rowsW pk rows z c h) i.val := by
      rw [eout,ew,er,encoded,getElem!_pos (rowsW pk rows z c h) i.val
        (by unfold rowsW w1; rw [_root_.Array.size_ofFn]; exact hi)]
      simp only [rowsW,w1,_root_.Array.getElem_ofFn]
    rw [eu,e]

end MlRelease.VerifyRow
