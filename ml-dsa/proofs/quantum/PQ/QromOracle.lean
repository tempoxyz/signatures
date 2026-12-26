/-
Quantum Random Oracle Model (QROM) query-complexity bounds for ML-DSA's SHAKE-256 oracles:
- Commitment hash `H : X → CommitHashBytes p` (256 / 384 / 512-bit challenge hash `c̃`)
- Message hash `H_μ : X → Bytes 64` (512-bit `μ = H(tr || M')`)
- Matrix expansion `ExpandA : Bytes 32 → TqMatrix p.k p.l`

Built directly on `VCVio.Quantum.Oracle.ParallelPreimage` (Zalka / Grover parallel search
optimality).
-/

module

public import VCVio.Quantum.Oracle.ParallelPreimage
public import Extern.MLDSA.Instance

public section

namespace MldsaQuantum.PQ

open MeasureTheory Quantum MLDSA MLDSA.Concrete
open scoped ENNReal

universe u v w

/-- Canonical byte equivalence `UInt8 ≃ ZMod 256` (mod-256 additive group for QROM oracles). -/
noncomputable def byteEquivZMod : Byte ≃ ZMod 256 where
  toFun b := (b.toNat : ZMod 256)
  invFun z := UInt8.ofNat z.val
  left_inv b := by
    dsimp only
    rw [ZMod.val_natCast_of_lt b.toNat_lt, UInt8.ofNat_toNat]
  right_inv z := by
    dsimp only
    have hlt : z.val < 256 := ZMod.val_lt z
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt, ZMod.natCast_zmod_val]

/-- Canonical `AddCommGroup` on `Bytes n` (componentwise mod-256 byte addition). -/
noncomputable instance instAddCommGroupBytes (n : ℕ) : AddCommGroup (Bytes n) :=
  let e : Bytes n ≃ (Fin n → ZMod 256) :=
    { toFun := fun v i => byteEquivZMod (v.get i)
      invFun := fun f => Vector.ofFn (fun i => byteEquivZMod.symm (f i))
      left_inv := fun v => by
        apply Vector.ext; intro i hi
        simp [Vector.get_eq_getElem]
      right_inv := fun f => by
        funext i; simp [Vector.get_ofFn] }
  e.addCommGroup

/-- Canonical `AddCommGroup` on `TqMatrix k l` (componentwise polynomial addition in `Rq`). -/
noncomputable instance instAddCommGroupTqMatrix (k l : ℕ) : AddCommGroup (TqMatrix k l) :=
  let e : TqMatrix k l ≃ (Fin k → Fin l → Rq) :=
    { toFun := fun M i j => ((M.get i).get j).coeffs
      invFun := fun f => Vector.ofFn (fun i => Vector.ofFn (fun j => ⟨f i j⟩))
      left_inv := fun M => by
        apply Vector.ext; intro i hi
        apply Vector.ext; intro j hj
        simp [Vector.get_eq_getElem]
      right_inv := fun f => by
        funext i j; simp [Vector.get_ofFn] }
  e.addCommGroup

/-- **QROM parallel preimage bound for any ML-DSA SHAKE-256 oracle `H : X → Y`.**
A `q`-round quantum adversary issuing width-`k` parallel queries finds a preimage of
`target : Y` with probability at most `min(1, (1 + 2 q √k)² / |Y|)`. -/
theorem mldsa_qrom_preimage_le {X Y : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}
    (target : Y) (I : L.Interp)
    {x : QuantumComp L (qromBatchSpec X Y) W A} {q k : ℕ}
    (hq : x.IsTotalQueryBound q) (hk : x.IsWidthBound k)
    (ρ : SubState A) (guess : (Σ B, W B) → X) :
    preimageSearchAdvantage target I x ρ guess ≤ min 1
      (ENNReal.ofReal ((1 + 2 * (q : ℝ) * Real.sqrt k) ^ 2) / Fintype.card Y) :=
  preimageSearchAdvantage_le target I hq hk ρ guess

/-- **ML-DSA commitment hash `H` QROM preimage bound** for parameter set `p`
(output domain `CommitHashBytes p`: 32 bytes for ML-DSA-44, 48 bytes for ML-DSA-65,
64 bytes for ML-DSA-87). -/
theorem mldsa_commit_hash_preimage_le (p : Params) {X : Type}
    [Fintype X] [DecidableEq X]
    {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}
    (target : CommitHashBytes p) (I : L.Interp)
    {x : QuantumComp L (qromBatchSpec X (CommitHashBytes p)) W A} {q k : ℕ}
    (hq : x.IsTotalQueryBound q) (hk : x.IsWidthBound k)
    (ρ : SubState A) (guess : (Σ B, W B) → X) :
    preimageSearchAdvantage target I x ρ guess ≤ min 1
      (ENNReal.ofReal ((1 + 2 * (q : ℝ) * Real.sqrt k) ^ 2) /
        Fintype.card (CommitHashBytes p)) :=
  preimageSearchAdvantage_le target I hq hk ρ guess

/-- **ML-DSA message hash `μ = H(tr || M')` QROM preimage bound** (output domain `Bytes 64`,
512-bit SHAKE-256 digest). -/
theorem mldsa_hashMessage_preimage_le {X : Type}
    [Fintype X] [DecidableEq X]
    {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}
    (target : Bytes 64) (I : L.Interp)
    {x : QuantumComp L (qromBatchSpec X (Bytes 64)) W A} {q k : ℕ}
    (hq : x.IsTotalQueryBound q) (hk : x.IsWidthBound k)
    (ρ : SubState A) (guess : (Σ B, W B) → X) :
    preimageSearchAdvantage target I x ρ guess ≤ min 1
      (ENNReal.ofReal ((1 + 2 * (q : ℝ) * Real.sqrt k) ^ 2) / Fintype.card (Bytes 64)) :=
  preimageSearchAdvantage_le target I hq hk ρ guess

/-- **ML-DSA `ExpandA` QROM preimage bound** (seed domain `Bytes 32`, matrix output domain
`TqMatrix p.k p.l`). -/
theorem mldsa_expandA_preimage_le (p : Params)
    {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}
    (target : TqMatrix p.k p.l) (I : L.Interp)
    {x : QuantumComp L (qromBatchSpec (Bytes 32) (TqMatrix p.k p.l)) W A} {q k : ℕ}
    (hq : x.IsTotalQueryBound q) (hk : x.IsWidthBound k)
    (ρ : SubState A) (guess : (Σ B, W B) → Bytes 32) :
    preimageSearchAdvantage target I x ρ guess ≤ min 1
      (ENNReal.ofReal ((1 + 2 * (q : ℝ) * Real.sqrt k) ^ 2) /
        Fintype.card (TqMatrix p.k p.l)) :=
  preimageSearchAdvantage_le target I hq hk ρ guess

end MldsaQuantum.PQ
