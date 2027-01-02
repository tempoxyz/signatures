/-!
# SLH-DSA Gate A — All 12 Shipped FIPS 205 Parameter Sets

Formalizes all 12 FIPS 205 parameter sets implemented in `slh-dsa/src/hashes/{sha2,shake}.rs`
and `slh-dsa/src/parameters.rs` with exact pk/sk/sig/FORS/WOTS+/XMSS/hypertree byte sizes
and kernel-checked structural validity theorems.
-/

namespace SlhDsaGateA

inductive HashFamily where
  | sha2
  | shake
deriving DecidableEq, Repr, BEq

inductive ParamId where
  | sha2_128s
  | sha2_128f
  | sha2_192s
  | sha2_192f
  | sha2_256s
  | sha2_256f
  | shake_128s
  | shake_128f
  | shake_192s
  | shake_192f
  | shake_256s
  | shake_256f
deriving DecidableEq, Repr, BEq

def allParamIds : List ParamId :=
  [ .sha2_128s, .sha2_128f, .sha2_192s, .sha2_192f, .sha2_256s, .sha2_256f
  , .shake_128s, .shake_128f, .shake_192s, .shake_192f, .shake_256s, .shake_256f ]

theorem allParamIds_length : allParamIds.length = 12 := rfl

theorem mem_allParamIds (id : ParamId) : id ∈ allParamIds := by
  cases id <;> simp [allParamIds]

structure Params where
  family : HashFamily
  n : Nat
  h : Nat
  d : Nat
  hp : Nat
  a : Nat
  k : Nat
  lgW : Nat
  m : Nat
deriving DecidableEq, Repr

namespace Params

def w (p : Params) : Nat := 1 <<< p.lgW
def len1 (p : Params) : Nat := (8 * p.n) / p.lgW
def len2 (_p : Params) : Nat := 3
def wotsLen (p : Params) : Nat := p.len1 + p.len2
def wotsSigBytes (p : Params) : Nat := p.wotsLen * p.n
def xmssAuthBytes (p : Params) : Nat := p.hp * p.n
def xmssSigBytes (p : Params) : Nat := p.wotsSigBytes + p.xmssAuthBytes
def htSigBytes (p : Params) : Nat := p.d * p.xmssSigBytes
def forsMtSigBytes (p : Params) : Nat := (1 + p.a) * p.n
def forsSigBytes (p : Params) : Nat := p.k * p.forsMtSigBytes
def pkBytes (p : Params) : Nat := 2 * p.n
def skBytes (p : Params) : Nat := 4 * p.n
def sigBytes (p : Params) : Nat := p.n + p.forsSigBytes + p.htSigBytes
def sigBytesFormula (p : Params) : Nat := (1 + p.k * (1 + p.a) + p.h + p.d * p.wotsLen) * p.n
def mdBytes (p : Params) : Nat := (p.k * p.a + 7) / 8
def treeBytes (p : Params) : Nat := (p.h - p.hp + 7) / 8
def leafBytes (p : Params) : Nat := (p.hp + 7) / 8
def wordCount (p : Params) : Nat := p.n / 8
def supportsShakeBatchVerify (p : Params) : Bool := p.family == .shake

structure Valid (p : Params) : Prop where
  n_valid : p.n = 16 ∨ p.n = 24 ∨ p.n = 32
  lgW_eq : p.lgW = 4
  w_eq : p.w = 16
  h_eq : p.h = p.d * p.hp
  d_pos : 0 < p.d
  hp_pos : 0 < p.hp
  a_pos : 0 < p.a
  k_pos : 0 < p.k
  m_eq : p.m = p.mdBytes + p.treeBytes + p.leafBytes
  sigBytes_eq : p.sigBytes = p.sigBytesFormula
  wordCount_mul_eight : p.wordCount * 8 = p.n
  wordCount_pos : 0 < p.wordCount
  wordCount_le_four : p.wordCount ≤ 4
  shake_h_fits_rate : p.wordCount + 4 + 2 * p.wordCount < 17

end Params

def sha2_128s : Params := { family := .sha2,  n := 16, h := 63, d := 7,  hp := 9, a := 12, k := 14, lgW := 4, m := 30 }
def sha2_128f : Params := { family := .sha2,  n := 16, h := 66, d := 22, hp := 3, a := 6,  k := 33, lgW := 4, m := 34 }
def sha2_192s : Params := { family := .sha2,  n := 24, h := 63, d := 7,  hp := 9, a := 14, k := 17, lgW := 4, m := 39 }
def sha2_192f : Params := { family := .sha2,  n := 24, h := 66, d := 22, hp := 3, a := 8,  k := 33, lgW := 4, m := 42 }
def sha2_256s : Params := { family := .sha2,  n := 32, h := 64, d := 8,  hp := 8, a := 14, k := 22, lgW := 4, m := 47 }
def sha2_256f : Params := { family := .sha2,  n := 32, h := 68, d := 17, hp := 4, a := 9,  k := 35, lgW := 4, m := 49 }
def shake_128s : Params := { family := .shake, n := 16, h := 63, d := 7,  hp := 9, a := 12, k := 14, lgW := 4, m := 30 }
def shake_128f : Params := { family := .shake, n := 16, h := 66, d := 22, hp := 3, a := 6,  k := 33, lgW := 4, m := 34 }
def shake_192s : Params := { family := .shake, n := 24, h := 63, d := 7,  hp := 9, a := 14, k := 17, lgW := 4, m := 39 }
def shake_192f : Params := { family := .shake, n := 24, h := 66, d := 22, hp := 3, a := 8,  k := 33, lgW := 4, m := 42 }
def shake_256s : Params := { family := .shake, n := 32, h := 64, d := 8,  hp := 8, a := 14, k := 22, lgW := 4, m := 47 }
def shake_256f : Params := { family := .shake, n := 32, h := 68, d := 17, hp := 4, a := 9,  k := 35, lgW := 4, m := 49 }

def ParamId.params : ParamId → Params
  | .sha2_128s  => SlhDsaGateA.sha2_128s
  | .sha2_128f  => SlhDsaGateA.sha2_128f
  | .sha2_192s  => SlhDsaGateA.sha2_192s
  | .sha2_192f  => SlhDsaGateA.sha2_192f
  | .sha2_256s  => SlhDsaGateA.sha2_256s
  | .sha2_256f  => SlhDsaGateA.sha2_256f
  | .shake_128s => SlhDsaGateA.shake_128s
  | .shake_128f => SlhDsaGateA.shake_128f
  | .shake_192s => SlhDsaGateA.shake_192s
  | .shake_192f => SlhDsaGateA.shake_192f
  | .shake_256s => SlhDsaGateA.shake_256s
  | .shake_256f => SlhDsaGateA.shake_256f

def ParamId.expectedPkBytes : ParamId → Nat
  | .sha2_128s | .sha2_128f | .shake_128s | .shake_128f => 32
  | .sha2_192s | .sha2_192f | .shake_192s | .shake_192f => 48
  | .sha2_256s | .sha2_256f | .shake_256s | .shake_256f => 64

def ParamId.expectedSigBytes : ParamId → Nat
  | .sha2_128s | .shake_128s => 7856
  | .sha2_128f | .shake_128f => 17088
  | .sha2_192s | .shake_192s => 16224
  | .sha2_192f | .shake_192f => 35664
  | .sha2_256s | .shake_256s => 29792
  | .sha2_256f | .shake_256f => 49856

theorem all_params_valid (id : ParamId) : id.params.Valid := by
  cases id <;> exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem pkBytes_exact (id : ParamId) : id.params.pkBytes = id.expectedPkBytes := by
  cases id <;> rfl

theorem sigBytes_exact (id : ParamId) : id.params.sigBytes = id.expectedSigBytes := by
  cases id <;> rfl

theorem component_sizes_exact :
    sha2_128s.wotsLen = 35 ∧ sha2_128s.forsSigBytes = 2912 ∧ sha2_128s.htSigBytes = 4928 ∧
    sha2_128f.wotsLen = 35 ∧ sha2_128f.forsSigBytes = 3696 ∧ sha2_128f.htSigBytes = 13376 ∧
    sha2_192s.wotsLen = 51 ∧ sha2_192s.forsSigBytes = 6120 ∧ sha2_192s.htSigBytes = 10080 ∧
    sha2_192f.wotsLen = 51 ∧ sha2_192f.forsSigBytes = 7128 ∧ sha2_192f.htSigBytes = 28512 ∧
    sha2_256s.wotsLen = 67 ∧ sha2_256s.forsSigBytes = 10560 ∧ sha2_256s.htSigBytes = 19200 ∧
    sha2_256f.wotsLen = 67 ∧ sha2_256f.forsSigBytes = 11200 ∧ sha2_256f.htSigBytes = 38624 ∧
    shake_128s.wotsLen = 35 ∧ shake_128s.forsSigBytes = 2912 ∧ shake_128s.htSigBytes = 4928 ∧
    shake_128f.wotsLen = 35 ∧ shake_128f.forsSigBytes = 3696 ∧ shake_128f.htSigBytes = 13376 ∧
    shake_192s.wotsLen = 51 ∧ shake_192s.forsSigBytes = 6120 ∧ shake_192s.htSigBytes = 10080 ∧
    shake_192f.wotsLen = 51 ∧ shake_192f.forsSigBytes = 7128 ∧ shake_192f.htSigBytes = 28512 ∧
    shake_256s.wotsLen = 67 ∧ shake_256s.forsSigBytes = 10560 ∧ shake_256s.htSigBytes = 19200 ∧
    shake_256f.wotsLen = 67 ∧ shake_256f.forsSigBytes = 11200 ∧ shake_256f.htSigBytes = 38624 := by
  decide

end SlhDsaGateA
