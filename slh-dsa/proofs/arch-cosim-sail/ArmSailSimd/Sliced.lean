import ArmSailSimd.ArmSailSimd

set_option maxHeartbeats 1_000_000_000
set_option maxRecDepth 1_000_000
set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true

-- https://github.com/leanprover/lean4/issues/13858
-- https://github.com/leanprover/lean4/issues/15685
set_option backward.do.legacy true

-- https://github.com/leanprover/lean4/issues/15661
set_option cleanup.letToHave false

open Sail
open Sail.ConcurrencyInterfaceV1

noncomputable section
namespace ArmSailSimd

open ConcurrencyInterfaceV1

namespace Functions

open option
open exception
open __InstrEnc
open VBitOp
open Unpredictable
open TMFailure
open Signal
open SecurityState
open SMEExceptionType
open Register
open PASpace
open OpType
open LogicalOp
open InterruptID
open InstrSet
open Feature
open FPType
open FPRounding
open FPExc
open FPConvOp
open ExceptionalOccurrenceTargetState
open Exception
open CrossTriggerIn
open Constraint
open BranchType
open ArchVersion

/-- Type quantifiers: k_ex158384_ : Bool, k_ex158383_ : Bool -/
def neq_bool (x : Bool) (y : Bool) : Bool :=
  (! (x == y))

/-- Type quantifiers: n : Int, m : Int -/
def _shl_int_general (m : Int) (n : Int) : Int :=
  if ((n ≥b 0) : Bool)
  then (Int.shiftl m n)
  else (Int.shiftr m (Neg.neg n))

/-- Type quantifiers: n : Int, m : Int -/
def _shr_int_general (m : Int) (n : Int) : Int :=
  if ((n ≥b 0) : Bool)
  then (Int.shiftr m n)
  else (Int.shiftl m (Neg.neg n))

/-- Type quantifiers: m : Int, n : Int -/
def fdiv_int (n : Int) (m : Int) : Int :=
  if (((n <b 0) && (m >b 0)) : Bool)
  then ((Int.tdiv (n +i 1) m) -i 1)
  else
  (if (((n >b 0) && (m <b 0)) : Bool)
  then ((Int.tdiv (n -i 1) m) -i 1)
  else (Int.tdiv n m))

/-- Type quantifiers: m : Int, n : Int -/
def fmod_int (n : Int) (m : Int) : Int :=
  (n -i (m *i (fdiv_int n m)))

/-- Type quantifiers: len : Nat, k_v : Nat, len ≥ 0 ∧ k_v ≥ 0 -/
def sail_mask (len : Nat) (v : (BitVec k_v)) : (BitVec len) :=
  if ((len ≤b (Sail.BitVec.length v)) : Bool)
  then (Sail.BitVec.truncate v len)
  else (Sail.BitVec.zeroExtend v len)

/-- Type quantifiers: i : Int, hi : Int, lo : Int, lo ≤ hi -/
def integer_subrange (i : Int) (hi : Int) (lo : Int) : (BitVec (hi - lo + 1)) :=
  (get_slice_int ((hi -i lo) +i 1) i lo)

/-- Type quantifiers: i : Int, n : Int -/
def integer_access (i : Int) (n : Int) : (BitVec 1) :=
  (BitVec.access (integer_subrange i n n) 0)

/-- Type quantifiers: i : Int, hi : Nat, lo : Nat, 0 ≤ lo ∧ lo ≤ hi -/
def integer_update_subrange (i : Int) (hi : Nat) (lo : Nat) (x : (BitVec (hi - lo + 1))) : Int :=
  (set_slice_int ((hi -i lo) +i 1) i lo x)

/-- Type quantifiers: n : Nat, n ≥ 0 -/
def sail_ones (n : Nat) : (BitVec n) :=
  (Complement.complement (BitVec.zero n))

/-- Type quantifiers: l : Int, i : Int, n : Nat, n ≥ 0 -/
def slice_mask {n : _} (i : Int) (l : Int) : (BitVec n) :=
  if ((l ≥b n) : Bool)
  then ((sail_ones n) <<< i)
  else
    (let one : (BitVec n) := (sail_mask n (1#1 : (BitVec 1)))
    (((one <<< l) - one) <<< i))

/-- Type quantifiers: n : Nat, n > 0 -/
def to_bytes_le {n : _} (b : (BitVec (8 * n))) : (Vector (BitVec 8) n) := Id.run do
  let res := (vectorInit (BitVec.zero 8))
  let loop_i_lower := 0
  let loop_i_upper := (n -i 1)
  let mut loop_vars := res
  for i in [loop_i_lower:loop_i_upper:1]i do
    let res := loop_vars
    loop_vars := (vectorUpdate res i (Sail.BitVec.extractLsb b ((8 *i i) +i 7) (8 *i i)))
  (pure loop_vars)

/-- Type quantifiers: n : Nat, n > 0 -/
def from_bytes_le {n : _} (v : (Vector (BitVec 8) n)) : (BitVec (8 * n)) := Id.run do
  let res := (BitVec.zero (8 *i n))
  let loop_i_lower := 0
  let loop_i_upper := (n -i 1)
  let mut loop_vars := res
  for i in [loop_i_lower:loop_i_upper:1]i do
    let res := loop_vars
    loop_vars := (Sail.BitVec.updateSubrange res ((8 *i i) +i 7) (8 *i i) (GetElem?.getElem! v i))
  (pure loop_vars)

/-- Type quantifiers: k_n : Int -/
def concat_str_bits (str : String) (x : (BitVec k_n)) : String :=
  (HAppend.hAppend str (BitVec.toFormatted x))

/-- Type quantifiers: x : Int -/
def concat_str_dec (str : String) (x : Int) : String :=
  (HAppend.hAppend str (Int.repr x))

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64, 128] -/
def reverse_endianness (xs : (BitVec k_n)) : (BitVec k_n) :=
  let len := (Sail.BitVec.length xs)
  if ((len == 8) : Bool)
  then xs
  else
  (if ((len == 16) : Bool)
  then ((Sail.BitVec.extractLsb xs 7 0) +++ (Sail.BitVec.extractLsb xs 15 8))
  else
  (if ((len == 32) : Bool)
  then ((Sail.BitVec.extractLsb xs 7 0) +++ ((Sail.BitVec.extractLsb xs 15 8) +++ ((Sail.BitVec.extractLsb xs 23 16) +++ (Sail.BitVec.extractLsb xs 31 24))))
  else
  (if ((len == 64) : Bool)
  then ((Sail.BitVec.extractLsb xs 7 0) +++ ((Sail.BitVec.extractLsb xs 15 8) +++ ((Sail.BitVec.extractLsb xs 23 16) +++ ((Sail.BitVec.extractLsb xs 31 24) +++ ((Sail.BitVec.extractLsb xs 39 32) +++ ((Sail.BitVec.extractLsb xs 47 40) +++ ((Sail.BitVec.extractLsb xs 55 48) +++ (Sail.BitVec.extractLsb xs 63 56))))))))
  else ((Sail.BitVec.extractLsb xs 7 0) +++ ((Sail.BitVec.extractLsb xs 15 8) +++ ((Sail.BitVec.extractLsb xs 23 16) +++ ((Sail.BitVec.extractLsb xs 31 24) +++ ((Sail.BitVec.extractLsb xs 39 32) +++ ((Sail.BitVec.extractLsb xs 47 40) +++ ((Sail.BitVec.extractLsb xs 55 48) +++ ((Sail.BitVec.extractLsb xs 63 56) +++ ((Sail.BitVec.extractLsb xs 71 64) +++ ((Sail.BitVec.extractLsb xs 79 72) +++ ((Sail.BitVec.extractLsb xs 87 80) +++ ((Sail.BitVec.extractLsb xs 95 88) +++ ((Sail.BitVec.extractLsb xs 103 96) +++ ((Sail.BitVec.extractLsb xs 111 104) +++ ((Sail.BitVec.extractLsb xs 119 112) +++ (Sail.BitVec.extractLsb xs 127 120)))))))))))))))))))

/-- Type quantifiers: k_a : Type -/
def is_none (opt : (Option k_a)) : Bool :=
  match opt with
  | .some _ => false
  | none => true

/-- Type quantifiers: k_a : Type -/
def is_some (opt : (Option k_a)) : Bool :=
  match opt with
  | .some _ => true
  | none => false

/-- Type quantifiers: k_n : Int, m : Nat, m ≥ 0 -/
def extzv {m : _} (v : (BitVec k_n)) : (BitVec m) :=
  if ((m <b (Sail.BitVec.length v)) : Bool)
  then (Sail.BitVec.truncate v m)
  else (Sail.BitVec.zeroExtend v m)

/-- Type quantifiers: k_n : Int, m : Nat, m ≥ 0 -/
def extsv {m : _} (v : (BitVec k_n)) : (BitVec m) :=
  if ((m <b (Sail.BitVec.length v)) : Bool)
  then (Sail.BitVec.truncate v m)
  else (Sail.BitVec.signExtend v m)

/-- Type quantifiers: j : Int, i : Int, k_n : Nat, k_n ≥ 0 -/
def is_zero_subrange (xs : (BitVec k_n)) (i : Int) (j : Int) : Bool :=
  ((xs &&& (slice_mask (n := (Sail.BitVec.length xs)) j ((i -i j) +i 1))) == (extzv (m := (Sail.BitVec.length xs)) (0#1 : (BitVec 1))))

/-- Type quantifiers: l : Int, i : Int, k_n : Nat, k_n ≥ 0 -/
def is_zeros_slice (xs : (BitVec k_n)) (i : Int) (l : Int) : Bool :=
  ((xs &&& (slice_mask (n := (Sail.BitVec.length xs)) i l)) == (extzv (m := (Sail.BitVec.length xs)) (0#1 : (BitVec 1))))

/-- Type quantifiers: j : Int, i : Int, k_n : Nat, k_n ≥ 0 -/
def is_ones_subrange (xs : (BitVec k_n)) (i : Int) (j : Int) : Bool :=
  let m : (BitVec k_n) := (slice_mask (n := (Sail.BitVec.length xs)) j ((i -i j) +i 1))
  ((xs &&& m) == m)

/-- Type quantifiers: j : Int, i : Int, k_n : Nat, k_n ≥ 0 -/
def is_ones_slice (xs : (BitVec k_n)) (i : Int) (j : Int) : Bool :=
  let m : (BitVec k_n) := (slice_mask (n := (Sail.BitVec.length xs)) i j)
  ((xs &&& m) == m)

/-- Type quantifiers: l' : Int, i' : Int, l : Int, i : Int, k_n : Nat, k_m : Nat, r : Nat, k_n ≥ 0 ∧ k_m ≥ 0 ∧ r ≥ 0 -/
def slice_slice_concat {r : _} (xs : (BitVec k_n)) (i : Int) (l : Int) (ys : (BitVec k_m)) (i' : Int) (l' : Int) : (BitVec r) :=
  let xs := ((xs &&& (slice_mask (n := (Sail.BitVec.length xs)) i l)) >>> i)
  let ys := ((ys &&& (slice_mask (n := (Sail.BitVec.length ys)) i' l')) >>> i')
  (((extzv (m := r) xs) <<< l') ||| (extzv (m := r) ys))

/-- Type quantifiers: i : Int, k_n : Nat, l : Int, l' : Int, k_n ≥ 0 ∧ (l + l') ≥ 0 -/
def slice_zeros_concat (xs : (BitVec k_n)) (i : Int) (l : Int) (l' : Int) : (BitVec (l + l')) :=
  let xs := ((xs &&& (slice_mask (n := (Sail.BitVec.length xs)) i l)) >>> i)
  ((extzv (m := (l +i l')) xs) <<< l')

/-- Type quantifiers: k_n : Nat, hi : Int, lo : Int, l' : Int, k_n ≥ 0 ∧ (hi - lo + 1 + l') ≥ 0 -/
def subrange_zeros_concat (xs : (BitVec k_n)) (hi : Int) (lo : Int) (l' : Int) : (BitVec (hi - lo + 1 + l')) :=
  (slice_zeros_concat xs lo ((hi -i lo) +i 1) l')

/-- Type quantifiers: j' : Int, i' : Int, j : Int, i : Int, k_n : Nat, k_n ≥ 0 -/
def subrange_subrange_eq (xs : (BitVec k_n)) (i : Int) (j : Int) (ys : (BitVec k_n)) (i' : Int) (j' : Int) : Bool :=
  let xs := ((xs &&& (slice_mask (n := (Sail.BitVec.length ys)) j ((i -i j) +i 1))) >>> j)
  let ys := ((ys &&& (slice_mask (n := (Sail.BitVec.length ys)) j' ((i' -i j') +i 1))) >>> j')
  (xs == ys)

/-- Type quantifiers: k_n : Nat, i : Int, j : Int, k_m : Nat, i' : Int, j' : Int, s : Nat, s ≥ 0 ∧ k_n ≥ 0 ∧ k_m ≥ 0 -/
def subrange_subrange_concat {s : _} (xs : (BitVec k_n)) (i : Int) (j : Int) (ys : (BitVec k_m)) (i' : Int) (j' : Int) : (BitVec s) :=
  let xs := ((xs &&& (slice_mask (n := (Sail.BitVec.length xs)) j ((i -i j) +i 1))) >>> j)
  let ys := ((ys &&& (slice_mask (n := (Sail.BitVec.length ys)) j' ((i' -i j') +i 1))) >>> j')
  (((extzv (m := s) xs) <<< ((i' -i j') +i 1)) ||| (extzv (m := s) ys))

/-- Type quantifiers: shift : Int, j : Int, i : Int, k_n : Nat, m : Nat, k_n ≥ 0 ∧ m ≥ 0 -/
def place_subrange {m : _} (xs : (BitVec k_n)) (i : Int) (j : Int) (shift : Int) : (BitVec m) :=
  let xs := ((xs &&& (slice_mask (n := (Sail.BitVec.length xs)) j ((i -i j) +i 1))) >>> j)
  ((extzv (m := m) xs) <<< shift)

/-- Type quantifiers: shift : Int, l : Int, i : Int, k_n : Nat, m : Nat, k_n ≥ 0 ∧ m ≥ 0 -/
def place_slice {m : _} (xs : (BitVec k_n)) (i : Int) (l : Int) (shift : Int) : (BitVec m) :=
  let xs := ((xs &&& (slice_mask (n := (Sail.BitVec.length xs)) i l)) >>> i)
  ((extzv (m := m) xs) <<< shift)

/-- Type quantifiers: l : Int, i : Int, n : Nat, n ≥ 0 -/
def set_slice_zeros {n : _} (xs : (BitVec n)) (i : Int) (l : Int) : (BitVec n) :=
  let ys : (BitVec n) := (slice_mask (n := n) i l)
  (xs &&& (Complement.complement ys))

/-- Type quantifiers: lo : Int, hi : Int, n : Nat, n ≥ 0 -/
def set_subrange_zeros {n : _} (xs : (BitVec n)) (hi : Int) (lo : Int) : (BitVec n) :=
  (set_slice_zeros (n := n) xs lo ((hi -i lo) +i 1))

/-- Type quantifiers: l : Int, i : Int, k_n : Nat, m : Nat, k_n ≥ 0 ∧ m ≥ 0 -/
def zext_slice {m : _} (xs : (BitVec k_n)) (i : Int) (l : Int) : (BitVec m) :=
  let xs := ((xs &&& (slice_mask (n := (Sail.BitVec.length xs)) i l)) >>> i)
  (extzv (m := m) xs)

/-- Type quantifiers: j : Int, i : Int, k_n : Nat, m : Nat, k_n ≥ 0 ∧ m ≥ 0 -/
def zext_subrange {m : _} (xs : (BitVec k_n)) (i : Int) (j : Int) : (BitVec m) :=
  (zext_slice (m := m) xs j ((i -i j) +i 1))

/-- Type quantifiers: l : Int, i : Int, k_n : Nat, m : Nat, k_n ≥ 0 ∧ m ≥ 0 -/
def sext_slice {m : _} (xs : (BitVec k_n)) (i : Int) (l : Int) : (BitVec m) :=
  let xs := (BitVec.sshiftRight ((xs &&& (slice_mask (n := (Sail.BitVec.length xs)) i l)) <<< (((Sail.BitVec.length xs) -i i) -i l)) ((Sail.BitVec.length xs) -i l))
  (extsv (m := m) xs)

/-- Type quantifiers: j : Int, i : Int, k_n : Nat, m : Nat, k_n ≥ 0 ∧ m ≥ 0 -/
def sext_subrange {m : _} (xs : (BitVec k_n)) (i : Int) (j : Int) : (BitVec m) :=
  (sext_slice (m := m) xs j ((i -i j) +i 1))

/-- Type quantifiers: shift : Int, l : Int, i : Int, k_n : Nat, m : Nat, k_n ≥ 0 ∧ m ≥ 0 -/
def place_slice_signed {m : _} (xs : (BitVec k_n)) (i : Int) (l : Int) (shift : Int) : (BitVec m) :=
  ((sext_slice (m := m) xs i l) <<< shift)

/-- Type quantifiers: shift : Int, j : Int, i : Int, k_n : Nat, m : Nat, k_n ≥ 0 ∧ m ≥ 0 -/
def place_subrange_signed {m : _} (xs : (BitVec k_n)) (i : Int) (j : Int) (shift : Int) : (BitVec m) :=
  (place_slice_signed (m := m) xs j ((i -i j) +i 1) shift)

/-- Type quantifiers: i : Int, k_n : Nat, l : Nat, k_n ≥ 0 ∧ l ≥ 0 -/
def unsigned_slice (xs : (BitVec k_n)) (i : Int) (l : Nat) : Int :=
  let xs := ((xs &&& (slice_mask (n := (Sail.BitVec.length xs)) i l)) >>> i)
  (Nat.mod (BitVec.toNat xs) (pow2 l))

/-- Type quantifiers: k_n : Nat, i : Int, j : Int, k_n ≥ 0 ∧ (i - j) ≥ 0 -/
def unsigned_subrange (xs : (BitVec k_n)) (i : Int) (j : Int) : Int :=
  let xs := ((xs &&& (slice_mask (n := (Sail.BitVec.length xs)) j ((i -i j) +i 1))) >>> j)
  (Nat.mod (BitVec.toNat xs) (pow2 ((i -i j) +i 1)))

/-- Type quantifiers: m : Int, n : Nat, n ≥ 0 -/
def zext_ones {n : _} (m : Int) : (BitVec n) :=
  let v : (BitVec n) := (extsv (m := n) (1#1 : (BitVec 1)))
  (v >>> (n -i m))

/-- Type quantifiers: n : Nat, s1 : Nat, e1 : Nat, k_n2 : Nat, s2 : Nat, e2 : Nat, 0 ≤ e1 ∧ e1 ≤ s1 ∧ s1 < n ∧ 0 ≤ e2 ∧ e2 ≤ s2 ∧ s2 < k_n2 ∧ (s1 - e1) = (s2 - e2) -/
def vector_update_subrange_from_subrange {n : _} (v1 : (BitVec n)) (s1 : Nat) (e1 : Nat) (v2 : (BitVec k_n2)) (s2 : Nat) (e2 : Nat) : (BitVec n) :=
  let xs := ((v2 &&& (slice_mask (n := (Sail.BitVec.length v2)) e2 ((s2 -i e2) +i 1))) >>> e2)
  let xs := ((extzv (m := n) xs) <<< e1)
  let ys := (v1 &&& (Complement.complement (slice_mask (n := (Sail.BitVec.length xs)) e1 ((s1 -i e1) +i 1))))
  (xs ||| ys)

/-- Type quantifiers: i : Int, n1 : Nat, s1 : Nat, e1 : Nat, s2 : Nat, e2 : Nat, 0 ≤ e1 ∧ e1 ≤ s1 ∧ s1 < n1 ∧ 0 ≤ e2 ∧ e2 ≤ s2 ∧ (s1 - e1) = (s2 - e2) -/
def vector_update_subrange_from_integer_subrange {n1 : _} (v1 : (BitVec n1)) (s1 : Nat) (e1 : Nat) (i : Int) (s2 : Nat) (e2 : Nat) : (BitVec n1) :=
  let v2 : (BitVec n1) := (get_slice_int n1 i e2)
  (vector_update_subrange_from_subrange (n := n1) v1 s1 e1 v2 (s2 -i e2) 0)

/-- Type quantifiers: k_a : Type, k_b : Type -/
def is_ok (r : (Result k_a k_b)) : Bool :=
  match r with
  | .Ok _ => true
  | .Err _ => false

/-- Type quantifiers: k_a : Type, k_b : Type -/
def is_err (r : (Result k_a k_b)) : Bool :=
  match r with
  | .Ok _ => false
  | .Err _ => true

/-- Type quantifiers: k_a : Type, k_b : Type -/
def ok_option (r : (Result k_a k_b)) : (Option k_a) :=
  match r with
  | .Ok x => (some x)
  | .Err _ => none

/-- Type quantifiers: k_a : Type, k_b : Type -/
def err_option (r : (Result k_a k_b)) : (Option k_b) :=
  match r with
  | .Ok _ => none
  | .Err err => (some err)

/-- Type quantifiers: k_a : Type, k_b : Type -/
def unwrap_or (r : (Result k_a k_b)) (y : k_a) : k_a :=
  match r with
  | .Ok x => x
  | .Err _ => y

/-- Type quantifiers: k_n : Nat, k_n > 0 -/
def sail_instr_announce (x_0 : (BitVec k_n)) : Unit :=
  ()

/-- Type quantifiers: x_0 : Nat, List.elem x_0 [32, 64] -/
def sail_branch_announce (x_0 : Nat) (x_1 : (BitVec x_0)) : Unit :=
  ()

def sail_reset_registers (_ : Unit) : Unit :=
  ()

def sail_synchronize_registers (_ : Unit) : Unit :=
  ()

/-- Type quantifiers: k_a : Type -/
def sail_mark_register (x_0 : (RegisterRef k_a)) (x_1 : String) : Unit :=
  ()

/-- Type quantifiers: k_a : Type, k_b : Type -/
def sail_mark_register_pair (x_0 : (RegisterRef k_a)) (x_1 : (RegisterRef k_b)) (x_2 : String) : Unit :=
  ()

/-- Type quantifiers: k_a : Type -/
def sail_ignore_write_to (reg : (RegisterRef k_a)) : Unit :=
  (sail_mark_register reg "ignore_write")

/-- Type quantifiers: k_a : Type -/
def sail_pick_dependency (reg : (RegisterRef k_a)) : Unit :=
  (sail_mark_register reg "pick")

/-- Type quantifiers: k_n : Nat, k_n ≥ 0 -/
def __monomorphize (bv : (BitVec k_n)) : (BitVec k_n) :=
  bv

/-- Type quantifiers: n : Int -/
def __monomorphize_int (n : Int) : Int :=
  n

/-- Type quantifiers: k_b : Bool -/
def __monomorphize_bool (b : Bool) : Bool :=
  b

def undefined_Access_variety (_ : Unit) : SailM Access_variety := do
  (internal_pick [AV_plain, AV_exclusive, AV_atomic_rmw])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 2 -/
def Access_variety_of_num (arg_ : Nat) : Access_variety :=
  match arg_ with
  | 0 => AV_plain
  | 1 => AV_exclusive
  | _ => AV_atomic_rmw

def num_of_Access_variety (arg_ : Access_variety) : Int :=
  match arg_ with
  | .AV_plain => 0
  | .AV_exclusive => 1
  | .AV_atomic_rmw => 2

def undefined_Access_strength (_ : Unit) : SailM Access_strength := do
  (internal_pick [AS_normal, AS_rel_or_acq, AS_acq_rcpc])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 2 -/
def Access_strength_of_num (arg_ : Nat) : Access_strength :=
  match arg_ with
  | 0 => AS_normal
  | 1 => AS_rel_or_acq
  | _ => AS_acq_rcpc

def num_of_Access_strength (arg_ : Access_strength) : Int :=
  match arg_ with
  | .AS_normal => 0
  | .AS_rel_or_acq => 1
  | .AS_acq_rcpc => 2

def undefined_Explicit_access_kind (_ : Unit) : SailM Explicit_access_kind := do
  (pure { variety := ← (do (undefined_Access_variety ()))
          strength := ← (do (undefined_Access_strength ())) })

/-- Type quantifiers: k_n : Nat, k_vasize : Nat, k_pa : Type, k_translation_summary : Type, k_arch_ak : Type, k_n > 0 ∧ k_vasize > 0 -/
def mem_read_request_is_exclusive (request : (Mem_read_request k_n k_vasize k_pa k_translation_summary k_arch_ak)) : Bool :=
  match request.access_kind with
  | .AK_explicit eak =>
    (match eak.variety with
    | .AV_exclusive => true
    | _ => false)
  | _ => false

/-- Type quantifiers: k_n : Nat, k_vasize : Nat, k_pa : Type, k_translation_summary : Type, k_arch_ak : Type, k_n > 0 ∧ k_vasize > 0 -/
def mem_read_request_is_ifetch (request : (Mem_read_request k_n k_vasize k_pa k_translation_summary k_arch_ak)) : Bool :=
  match request.access_kind with
  | .AK_ifetch () => true
  | _ => false

def __monomorphize_reads : Bool := false

def __monomorphize_writes : Bool := false

/-- Type quantifiers: k_n : Nat, k_vasize : Nat, k_pa : Type, k_translation_summary : Type, k_arch_ak : Type, k_n > 0 ∧ k_vasize > 0 -/
def mem_write_request_is_exclusive (request : (Mem_write_request k_n k_vasize k_pa k_translation_summary k_arch_ak)) : Bool :=
  match request.access_kind with
  | .AK_explicit eak =>
    (match eak.variety with
    | .AV_exclusive => true
    | _ => false)
  | _ => false

/-- Type quantifiers: x_0 : Nat, List.elem x_0 [32, 64] -/
def sail_address_announce (x_0 : Nat) (x_1 : (BitVec x_0)) : Unit :=
  ()

/-- Type quantifiers: n : Nat, n ≥ 0 -/
def Ones {n : _} : (BitVec n) :=
  (sail_ones n)

/-- Type quantifiers: n : Nat, n ≥ 0 -/
def Zeros {n : _} : (BitVec n) :=
  (BitVec.zero n)

/-- Type quantifiers: k_n : Nat, k_n ≥ 0 -/
def IsZero (x : (BitVec k_n)) : Bool :=
  (x == (BitVec.zero (Sail.BitVec.length x)))

/-- Type quantifiers: k_n : Nat, k_n ≥ 0 -/
def IsOnes (x : (BitVec k_n)) : Bool :=
  (x == (sail_ones (Sail.BitVec.length x)))

def Bit (b : (BitVec 1)) : (BitVec 1) :=
  (BitVec.access b 0)

/-- Type quantifiers: y : Int, x : Int -/
def Align_int (x : Int) (y : Int) : Int :=
  ((fdiv_int x y) *i y)

/-- Type quantifiers: k_ex158489_ : Bool -/
def ThrowSError (iesb_req : Bool) : SailM Unit := do
  sailThrow ((Error_SError iesb_req))

/-- Type quantifiers: n : Nat, n ≥ 0 -/
def __UNKNOWN_bits (n : Nat) : SailM (BitVec n) := do
  (undefined_bitvector n)

def __UNKNOWN_integer (_ : Unit) : SailM Int := do
  (undefined_int ())

def __UNKNOWN_boolean (_ : Unit) : SailM Bool := do
  (undefined_bool ())

def __UNKNOWN_bit (_ : Unit) : SailM (BitVec 1) := do
  (undefined_bitvector 1)

def EndOfInstruction (_ : Unit) : SailM Unit := do
  sailThrow ((Error_ExceptionTaken ()))

/-- Type quantifiers: k_N : Nat, shift : Nat, k_N > 0 ∧ shift ≥ 0 -/
def ROR (x : (BitVec k_N)) (shift : Nat) : (BitVec k_N) :=
  if ((shift == 0) : Bool)
  then x
  else
    (let m := (Nat.mod shift (Sail.BitVec.length x))
    ((x >>> m) ||| (x <<< ((Sail.BitVec.length x) -i m))))

/-- Type quantifiers: k_N : Nat, k_is_unsigned : Bool, k_N ≥ 0 -/
def asl_Int (x : (BitVec k_N)) (is_unsigned : Bool) : SailM Int := do
  let result ← do
    if (is_unsigned : Bool)
    then (pure (BitVec.toNat x))
    else
      (do
        sail_assert ((Sail.BitVec.length x) >b 0) "src/builtins.sail:134.33-134.34"
        (pure (BitVec.toInt x)))
  (pure result)

/-- Type quantifiers: k_N : Nat, e : Int, size : Nat, k_N ≥ 0 ∧ size ≥ 0 ∧ (e * size) ≤ (e * size + size - 1) ∨ (not (e ≥ 0 ∧ ((e + 1) * size) ≤ k_N)) -/
def Elem_read (vector_name : (BitVec k_N)) (e : Int) (size : Nat) : SailM (BitVec size) := do
  sail_assert ((e ≥b 0) && (((e +i 1) *i size) ≤b (Sail.BitVec.length vector_name))) "src/builtins.sail:195.40-195.41"
  (pure (Sail.BitVec.extractLsb vector_name (((e *i size) +i size) -i 1) (e *i size)))

/-- Type quantifiers: k_N : Nat, e : Int, size : Nat, k_N ≥ 0 ∧ size ≥ 0 ∧ (e * size) ≤ ((e + 1) * size - 1) ∨ (not (e ≥ 0 ∧ ((e + 1) * size) ≤ k_N)) -/
def Elem_set (vector_name__arg : (BitVec k_N)) (e : Int) (size : Nat) (value_name : (BitVec size)) : SailM (BitVec k_N) := do
  let vector_name : (BitVec k_N) := vector_name__arg
  sail_assert ((e ≥b 0) && (((e +i 1) *i size) ≤b (Sail.BitVec.length vector_name__arg))) "src/builtins.sail:205.40-205.41"
  (pure (Sail.BitVec.updateSubrange vector_name (((e +i 1) *i size) -i 1) (e *i size) value_name))

def num_of_Feature (arg_ : Feature) : Int :=
  match arg_ with
  | .FEAT_AA32EL0 => 0
  | .FEAT_AA32EL1 => 1
  | .FEAT_AA32EL2 => 2
  | .FEAT_AA32EL3 => 3
  | .FEAT_AA64EL0 => 4
  | .FEAT_AA64EL1 => 5
  | .FEAT_AA64EL2 => 6
  | .FEAT_AA64EL3 => 7
  | .FEAT_EL0 => 8
  | .FEAT_EL1 => 9
  | .FEAT_EL2 => 10
  | .FEAT_EL3 => 11
  | .FEAT_AES => 12
  | .FEAT_AdvSIMD => 13
  | .FEAT_CSV2_1p1 => 14
  | .FEAT_CSV2_1p2 => 15
  | .FEAT_CSV2_2 => 16
  | .FEAT_CSV2_3 => 17
  | .FEAT_DoubleLock => 18
  | .FEAT_ETMv4 => 19
  | .FEAT_ETMv4p1 => 20
  | .FEAT_ETMv4p2 => 21
  | .FEAT_ETMv4p3 => 22
  | .FEAT_ETMv4p4 => 23
  | .FEAT_ETMv4p5 => 24
  | .FEAT_ETMv4p6 => 25
  | .FEAT_ETS2 => 26
  | .FEAT_FP => 27
  | .FEAT_GICv3 => 28
  | .FEAT_GICv3_LEGACY => 29
  | .FEAT_GICv3_TDIR => 30
  | .FEAT_GICv3p1 => 31
  | .FEAT_GICv4 => 32
  | .FEAT_GICv4p1 => 33
  | .FEAT_IVIPT => 34
  | .FEAT_PCSRv8 => 35
  | .FEAT_PMULL => 36
  | .FEAT_PMUv3 => 37
  | .FEAT_PMUv3_EXT => 38
  | .FEAT_PMUv3_EXT32 => 39
  | .FEAT_SHA1 => 40
  | .FEAT_SHA256 => 41
  | .FEAT_TRC_EXT => 42
  | .FEAT_TRC_SR => 43
  | .FEAT_nTLBPA => 44
  | .FEAT_CRC32 => 45
  | .FEAT_Debugv8p1 => 46
  | .FEAT_HAFDBS => 47
  | .FEAT_HPDS => 48
  | .FEAT_LOR => 49
  | .FEAT_LSE => 50
  | .FEAT_PAN => 51
  | .FEAT_PMUv3p1 => 52
  | .FEAT_RDM => 53
  | .FEAT_VHE => 54
  | .FEAT_VMID16 => 55
  | .FEAT_AA32BF16 => 56
  | .FEAT_AA32HPD => 57
  | .FEAT_AA32I8MM => 58
  | .FEAT_ASMv8p2 => 59
  | .FEAT_DPB => 60
  | .FEAT_Debugv8p2 => 61
  | .FEAT_EDHSR => 62
  | .FEAT_F32MM => 63
  | .FEAT_F64MM => 64
  | .FEAT_FP16 => 65
  | .FEAT_HPDS2 => 66
  | .FEAT_I8MM => 67
  | .FEAT_IESB => 68
  | .FEAT_LPA => 69
  | .FEAT_LSMAOC => 70
  | .FEAT_LVA => 71
  | .FEAT_MPAM => 72
  | .FEAT_PAN2 => 73
  | .FEAT_PCSRv8p2 => 74
  | .FEAT_RAS => 75
  | .FEAT_SHA3 => 76
  | .FEAT_SHA512 => 77
  | .FEAT_SM3 => 78
  | .FEAT_SM4 => 79
  | .FEAT_SPE => 80
  | .FEAT_SVE => 81
  | .FEAT_TTCNP => 82
  | .FEAT_UAO => 83
  | .FEAT_VPIPT => 84
  | .FEAT_XNX => 85
  | .FEAT_CCIDX => 86
  | .FEAT_CONSTPACFIELD => 87
  | .FEAT_EPAC => 88
  | .FEAT_FCMA => 89
  | .FEAT_FPAC => 90
  | .FEAT_FPACCOMBINE => 91
  | .FEAT_JSCVT => 92
  | .FEAT_LRCPC => 93
  | .FEAT_NV => 94
  | .FEAT_PACIMP => 95
  | .FEAT_PACQARMA3 => 96
  | .FEAT_PACQARMA5 => 97
  | .FEAT_PAuth => 98
  | .FEAT_SPEv1p1 => 99
  | .FEAT_AMUv1 => 100
  | .FEAT_BBM => 101
  | .FEAT_CNTSC => 102
  | .FEAT_DIT => 103
  | .FEAT_Debugv8p4 => 104
  | .FEAT_DotProd => 105
  | .FEAT_DoubleFault => 106
  | .FEAT_FHM => 107
  | .FEAT_FlagM => 108
  | .FEAT_IDST => 109
  | .FEAT_LRCPC2 => 110
  | .FEAT_LSE2 => 111
  | .FEAT_NV2 => 112
  | .FEAT_PMUv3p4 => 113
  | .FEAT_RASSAv1p1 => 114
  | .FEAT_RASv1p1 => 115
  | .FEAT_S2FWB => 116
  | .FEAT_SEL2 => 117
  | .FEAT_TLBIOS => 118
  | .FEAT_TLBIRANGE => 119
  | .FEAT_TRF => 120
  | .FEAT_TTL => 121
  | .FEAT_TTST => 122
  | .FEAT_BTI => 123
  | .FEAT_CSV2 => 124
  | .FEAT_CSV3 => 125
  | .FEAT_DPB2 => 126
  | .FEAT_E0PD => 127
  | .FEAT_EVT => 128
  | .FEAT_ExS => 129
  | .FEAT_FRINTTS => 130
  | .FEAT_FlagM2 => 131
  | .FEAT_GTG => 132
  | .FEAT_MTE => 133
  | .FEAT_MTE2 => 134
  | .FEAT_PMUv3p5 => 135
  | .FEAT_RNG => 136
  | .FEAT_RNG_TRAP => 137
  | .FEAT_SB => 138
  | .FEAT_SPECRES => 139
  | .FEAT_SSBS => 140
  | .FEAT_SSBS2 => 141
  | .FEAT_AMUv1p1 => 142
  | .FEAT_BF16 => 143
  | .FEAT_DGH => 144
  | .FEAT_ECV => 145
  | .FEAT_FGT => 146
  | .FEAT_HPMN0 => 147
  | .FEAT_MPAMv0p1 => 148
  | .FEAT_MPAMv1p1 => 149
  | .FEAT_MTPMU => 150
  | .FEAT_PAuth2 => 151
  | .FEAT_TWED => 152
  | .FEAT_AFP => 153
  | .FEAT_EBF16 => 154
  | .FEAT_HCX => 155
  | .FEAT_LPA2 => 156
  | .FEAT_LS64 => 157
  | .FEAT_LS64_ACCDATA => 158
  | .FEAT_LS64_V => 159
  | .FEAT_MTE3 => 160
  | .FEAT_PAN3 => 161
  | .FEAT_PMUv3p7 => 162
  | .FEAT_RPRES => 163
  | .FEAT_SPEv1p2 => 164
  | .FEAT_WFxT => 165
  | .FEAT_XS => 166
  | .FEAT_CMOW => 167
  | .FEAT_Debugv8p8 => 168
  | .FEAT_GICv3_NMI => 169
  | .FEAT_HBC => 170
  | .FEAT_MOPS => 171
  | .FEAT_NMI => 172
  | .FEAT_PMUv3_EXT64 => 173
  | .FEAT_PMUv3_TH => 174
  | .FEAT_PMUv3p8 => 175
  | .FEAT_SCTLR2 => 176
  | .FEAT_SPEv1p3 => 177
  | .FEAT_TCR2 => 178
  | .FEAT_TIDCP1 => 179
  | .FEAT_ADERR => 180
  | .FEAT_AIE => 181
  | .FEAT_ANERR => 182
  | .FEAT_CLRBHB => 183
  | .FEAT_CSSC => 184
  | .FEAT_Debugv8p9 => 185
  | .FEAT_DoubleFault2 => 186
  | .FEAT_ECBHB => 187
  | .FEAT_FGT2 => 188
  | .FEAT_HAFT => 189
  | .FEAT_LRCPC3 => 190
  | .FEAT_MTE4 => 191
  | .FEAT_MTE_ASYM_FAULT => 192
  | .FEAT_MTE_ASYNC => 193
  | .FEAT_MTE_CANONICAL_TAGS => 194
  | .FEAT_MTE_NO_ADDRESS_TAGS => 195
  | .FEAT_MTE_PERM => 196
  | .FEAT_MTE_STORE_ONLY => 197
  | .FEAT_MTE_TAGGED_FAR => 198
  | .FEAT_PCSRv8p9 => 199
  | .FEAT_PFAR => 200
  | .FEAT_PMUv3_EDGE => 201
  | .FEAT_PMUv3_ICNTR => 202
  | .FEAT_PMUv3_SS => 203
  | .FEAT_PMUv3p9 => 204
  | .FEAT_PRFMSLC => 205
  | .FEAT_RASSAv2 => 206
  | .FEAT_RASv2 => 207
  | .FEAT_RPRFM => 208
  | .FEAT_S1PIE => 209
  | .FEAT_S1POE => 210
  | .FEAT_S2PIE => 211
  | .FEAT_S2POE => 212
  | .FEAT_SPECRES2 => 213
  | .FEAT_SPE_CRR => 214
  | .FEAT_SPE_FDS => 215
  | .FEAT_SPEv1p4 => 216
  | .FEAT_SPMU => 217
  | .FEAT_THE => 218
  | .FEAT_DoPD => 219
  | .FEAT_ETE => 220
  | .FEAT_SVE2 => 221
  | .FEAT_SVE_AES => 222
  | .FEAT_SVE_BitPerm => 223
  | .FEAT_SVE_PMULL128 => 224
  | .FEAT_SVE_SHA3 => 225
  | .FEAT_SVE_SM4 => 226
  | .FEAT_TME => 227
  | .FEAT_TRBE => 228
  | .FEAT_ETEv1p1 => 229
  | .FEAT_BRBE => 230
  | .FEAT_ETEv1p2 => 231
  | .FEAT_RME => 232
  | .FEAT_SME => 233
  | .FEAT_SME_F64F64 => 234
  | .FEAT_SME_FA64 => 235
  | .FEAT_SME_I16I64 => 236
  | .FEAT_BRBEv1p1 => 237
  | .FEAT_MEC => 238
  | .FEAT_SME2 => 239
  | .FEAT_ABLE => 240
  | .FEAT_CHK => 241
  | .FEAT_D128 => 242
  | .FEAT_EBEP => 243
  | .FEAT_ETEv1p3 => 244
  | .FEAT_GCS => 245
  | .FEAT_ITE => 246
  | .FEAT_LSE128 => 247
  | .FEAT_LVA3 => 248
  | .FEAT_SEBEP => 249
  | .FEAT_SME2p1 => 250
  | .FEAT_SME_F16F16 => 251
  | .FEAT_SVE2p1 => 252
  | .FEAT_SVE_B16B16 => 253
  | .FEAT_SYSINSTR128 => 254
  | .FEAT_SYSREG128 => 255
  | .FEAT_TRBE_EXT => 256
  | .FEAT_TRBE_MPAM => 257

def IsFeatureImplemented (feat : Feature) : SailM Bool := do
  (pure (GetElem?.getElem! (← readReg FeatureImpl) (num_of_Feature feat)))

def Mk_SCRType (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_SCRType_EA (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _get_SCR_EL3_Type_EA (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _get_SCR_Type_EA (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _get_SCRType_FIQ (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def _get_SCR_EL3_Type_FIQ (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def _get_SCR_Type_FIQ (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def _get_SCRType_IRQ (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _get_SCR_EL3_Type_IRQ (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _get_SCR_Type_IRQ (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _get_SCRType_NS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _get_SCR_EL3_Type_NS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _get_SCR_Type_NS (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def Mk_SCTLRType (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_SCTLRType_DSSBS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 44 44)

def _get_HSCTLR_Type_DSSBS (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 31 31)

def _get_SCTLR_Type_DSSBS (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 31 31)

def _get_SCTLRType_IESB (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 21 21)

def _get_SCTLRType_NMI (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 61 61)

def _get_SCTLRType_SPAN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 23 23)

def _get_SCTLR_Type_SPAN (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 23 23)

def _get_SCTLRType_SPINTMASK (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 62 62)

def Mk_ESRType (v : (BitVec 64)) : (BitVec 64) :=
  v

def Mk_FPCRType (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_FPCRType_AH (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _get_FPCRType_AHP (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 26 26)

def _get_FPCRType_FIZ (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _get_FPCRType_FZ (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 24 24)

def _get_FPCRType_FZ16 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 19 19)

def _get_FPCRType_NEP (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def _get_FPCRType_UFE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 11 11)

def undefined_BRBSRCType (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_BRBSRCType (v : (BitVec 64)) : (BitVec 64) :=
  v

def undefined_BRBTGTType (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_BRBTGTType (v : (BitVec 64)) : (BitVec 64) :=
  v

def undefined_BRBINFType (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_Signal (_ : Unit) : SailM Signal := do
  (internal_pick [Signal_Low, Signal_High])

def CYCLE_COUNTER_ID : Nat := 31

def INSTRUCTION_COUNTER_ID : Nat := 32

def PMU_EVENT_L1D_CACHE_REFILL : (BitVec 16) := 0x0003#16

def PMU_EVENT_L1D_CACHE : (BitVec 16) := 0x0004#16

def PMU_EVENT_INST_RETIRED : (BitVec 16) := 0x0008#16

def PMU_EVENT_EXC_TAKEN : (BitVec 16) := 0x0009#16

def PMU_EVENT_BR_MIS_PRED : (BitVec 16) := 0x0010#16

def PMU_EVENT_BR_MIS_PRED_RETIRED : (BitVec 16) := 0x0022#16

def PMU_EVENT_L1D_TLB : (BitVec 16) := 0x0025#16

def PMU_EVENT_REMOTE_ACCESS : (BitVec 16) := 0x0031#16

def PMU_EVENT_LL_CACHE : (BitVec 16) := 0x0032#16

def PMU_EVENT_LL_CACHE_MISS : (BitVec 16) := 0x0033#16

def PMU_EVENT_DTLB_WALK : (BitVec 16) := 0x0034#16

def PMU_EVENT_L1D_CACHE_LMISS_RD : (BitVec 16) := 0x0039#16

def PMU_EVENT_L2D_CACHE_RD : (BitVec 16) := 0x0050#16

def PMU_EVENT_L2D_CACHE_LMISS_RD : (BitVec 16) := 0x4009#16

def PMU_EVENT_LDST_ALIGN_LAT : (BitVec 16) := 0x4020#16

def PMU_EVENT_SVE_PRED_EMPTY_SPEC : (BitVec 16) := 0x8075#16

def PMU_EVENT_SVE_PRED_PARTIAL_SPEC : (BitVec 16) := 0x8077#16

def PMU_EVENT_BRB_FILTRATE : (BitVec 16) := 0x811F#16

def PMU_EVENT_DSNP_HIT_RD : (BitVec 16) := 0x8194#16

def PMU_EVENT_L1D_CACHE_HITM_RD : (BitVec 16) := 0x8214#16

def PMU_EVENT_L2D_CACHE_HITM_RD : (BitVec 16) := 0x8215#16

def PMU_EVENT_L3D_CACHE_HITM_RD : (BitVec 16) := 0x8216#16

def PMU_EVENT_LL_CACHE_HITM_RD : (BitVec 16) := 0x8217#16

def PMU_EVENT_L1D_LFB_HIT_RD : (BitVec 16) := 0x8244#16

def PMU_EVENT_L2D_LFB_HIT_RD : (BitVec 16) := 0x8245#16

def PMU_EVENT_L3D_LFB_HIT_RD : (BitVec 16) := 0x8246#16

def PMU_EVENT_LL_LFB_HIT_RD : (BitVec 16) := 0x8247#16

def undefined_SecurityState (_ : Unit) : SailM SecurityState := do
  (internal_pick [SS_NonSecure, SS_Root, SS_Realm, SS_Secure])

def M32_User : (BitVec 5) := 0b10000#5

def M32_FIQ : (BitVec 5) := 0b10001#5

def M32_IRQ : (BitVec 5) := 0b10010#5

def M32_Svc : (BitVec 5) := 0b10011#5

def M32_Monitor : (BitVec 5) := 0b10110#5

def M32_Abort : (BitVec 5) := 0b10111#5

def M32_Hyp : (BitVec 5) := 0b11010#5

def M32_Undef : (BitVec 5) := 0b11011#5

def M32_System : (BitVec 5) := 0b11111#5

def EL3 : (BitVec 2) := 0b11#2

def EL2 : (BitVec 2) := 0b10#2

def EL1 : (BitVec 2) := 0b01#2

def EL0 : (BitVec 2) := 0b00#2

def undefined_ProcState (_ : Unit) : SailM ProcState := do
  (pure { N := ← (do (undefined_bitvector 1))
          Z := ← (do (undefined_bitvector 1))
          C := ← (do (undefined_bitvector 1))
          V := ← (do (undefined_bitvector 1))
          D := ← (do (undefined_bitvector 1))
          A := ← (do (undefined_bitvector 1))
          I := ← (do (undefined_bitvector 1))
          F := ← (do (undefined_bitvector 1))
          EXLOCK := ← (do (undefined_bitvector 1))
          PAN := ← (do (undefined_bitvector 1))
          UAO := ← (do (undefined_bitvector 1))
          DIT := ← (do (undefined_bitvector 1))
          TCO := ← (do (undefined_bitvector 1))
          PM := ← (do (undefined_bitvector 1))
          PPEND := ← (do (undefined_bitvector 1))
          BTYPE := ← (do (undefined_bitvector 2))
          ZA := ← (do (undefined_bitvector 1))
          SM := ← (do (undefined_bitvector 1))
          ALLINT := ← (do (undefined_bitvector 1))
          SS := ← (do (undefined_bitvector 1))
          IL := ← (do (undefined_bitvector 1))
          EL := ← (do (undefined_bitvector 2))
          nRW := ← (do (undefined_bitvector 1))
          SP := ← (do (undefined_bitvector 1))
          Q := ← (do (undefined_bitvector 1))
          GE := ← (do (undefined_bitvector 4))
          SSBS := ← (do (undefined_bitvector 1))
          IT := ← (do (undefined_bitvector 8))
          J := ← (do (undefined_bitvector 1))
          T := ← (do (undefined_bitvector 1))
          E := ← (do (undefined_bitvector 1))
          M := ← (do (undefined_bitvector 5)) })

def undefined_InstrSet (_ : Unit) : SailM InstrSet := do
  (internal_pick [InstrSet_A64, InstrSet_A32, InstrSet_T32])

def undefined_PASpace (_ : Unit) : SailM PASpace := do
  (internal_pick [PAS_NonSecure, PAS_Secure, PAS_Root, PAS_Realm])

def __UNKNOWN_PASpace (_ : Unit) : SailM PASpace := do
  (undefined_PASpace ())

def undefined_FullAddress (_ : Unit) : SailM FullAddress := do
  (pure { paspace := ← (do (undefined_PASpace ()))
          address := ← (do (undefined_bitvector 56)) })

def undefined_Constraint (_ : Unit) : SailM Constraint := do
  (internal_pick [Constraint_NONE, Constraint_UNKNOWN, Constraint_UNDEF, Constraint_UNDEFEL0, Constraint_NOP, Constraint_TRUE, Constraint_FALSE, Constraint_DISABLED, Constraint_UNCOND, Constraint_COND, Constraint_ADDITIONAL_DECODE, Constraint_WBSUPPRESS, Constraint_FAULT, Constraint_LIMITED_ATOMICITY, Constraint_NVNV1_00, Constraint_NVNV1_01, Constraint_NVNV1_11, Constraint_EL1TIMESTAMP, Constraint_EL2TIMESTAMP, Constraint_OSH, Constraint_ISH, Constraint_NSH, Constraint_NC, Constraint_WT, Constraint_WB, Constraint_FORCE, Constraint_FORCENOSLCHECK, Constraint_MAPTOALLOCATED, Constraint_PMSCR_PCT_VIRT])

def undefined_FPType (_ : Unit) : SailM FPType := do
  (internal_pick [FPType_Zero, FPType_Denormal, FPType_Nonzero, FPType_Infinity, FPType_QNaN, FPType_SNaN])

/-- Type quantifiers: n : Nat, 0 ≤ n ∧ n ≤ 30 -/
def read_gpr (n : Nat) : SailM (BitVec 64) := do
  match n with
  | 0 => readReg R0
  | 1 => readReg R1
  | 2 => readReg R2
  | 3 => readReg R3
  | 4 => readReg R4
  | 5 => readReg R5
  | 6 => readReg R6
  | 7 => readReg R7
  | 8 => readReg R8
  | 9 => readReg R9
  | 10 => readReg R10
  | 11 => readReg R11
  | 12 => readReg R12
  | 13 => readReg R13
  | 14 => readReg R14
  | 15 => readReg R15
  | 16 => readReg R16
  | 17 => readReg R17
  | 18 => readReg R18
  | 19 => readReg R19
  | 20 => readReg R20
  | 21 => readReg R21
  | 22 => readReg R22
  | 23 => readReg R23
  | 24 => readReg R24
  | 25 => readReg R25
  | 26 => readReg R26
  | 27 => readReg R27
  | 28 => readReg R28
  | 29 => readReg R29
  | _ => readReg R30

/-- Type quantifiers: n : Nat, lo : Nat, hi : Nat, 0 ≤ n ∧ n ≤ 30 ∧ 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 63 -/
def write_gpr_bits (n : Nat) (hi : Nat) (lo : Nat) (v : (BitVec (hi - lo + 1))) : SailM Unit := do
  match n with
  | 0 => writeReg R0 (Sail.BitVec.updateSubrange (← readReg R0) hi lo v)
  | 1 => writeReg R1 (Sail.BitVec.updateSubrange (← readReg R1) hi lo v)
  | 2 => writeReg R2 (Sail.BitVec.updateSubrange (← readReg R2) hi lo v)
  | 3 => writeReg R3 (Sail.BitVec.updateSubrange (← readReg R3) hi lo v)
  | 4 => writeReg R4 (Sail.BitVec.updateSubrange (← readReg R4) hi lo v)
  | 5 => writeReg R5 (Sail.BitVec.updateSubrange (← readReg R5) hi lo v)
  | 6 => writeReg R6 (Sail.BitVec.updateSubrange (← readReg R6) hi lo v)
  | 7 => writeReg R7 (Sail.BitVec.updateSubrange (← readReg R7) hi lo v)
  | 8 => writeReg R8 (Sail.BitVec.updateSubrange (← readReg R8) hi lo v)
  | 9 => writeReg R9 (Sail.BitVec.updateSubrange (← readReg R9) hi lo v)
  | 10 => writeReg R10 (Sail.BitVec.updateSubrange (← readReg R10) hi lo v)
  | 11 => writeReg R11 (Sail.BitVec.updateSubrange (← readReg R11) hi lo v)
  | 12 => writeReg R12 (Sail.BitVec.updateSubrange (← readReg R12) hi lo v)
  | 13 => writeReg R13 (Sail.BitVec.updateSubrange (← readReg R13) hi lo v)
  | 14 => writeReg R14 (Sail.BitVec.updateSubrange (← readReg R14) hi lo v)
  | 15 => writeReg R15 (Sail.BitVec.updateSubrange (← readReg R15) hi lo v)
  | 16 => writeReg R16 (Sail.BitVec.updateSubrange (← readReg R16) hi lo v)
  | 17 => writeReg R17 (Sail.BitVec.updateSubrange (← readReg R17) hi lo v)
  | 18 => writeReg R18 (Sail.BitVec.updateSubrange (← readReg R18) hi lo v)
  | 19 => writeReg R19 (Sail.BitVec.updateSubrange (← readReg R19) hi lo v)
  | 20 => writeReg R20 (Sail.BitVec.updateSubrange (← readReg R20) hi lo v)
  | 21 => writeReg R21 (Sail.BitVec.updateSubrange (← readReg R21) hi lo v)
  | 22 => writeReg R22 (Sail.BitVec.updateSubrange (← readReg R22) hi lo v)
  | 23 => writeReg R23 (Sail.BitVec.updateSubrange (← readReg R23) hi lo v)
  | 24 => writeReg R24 (Sail.BitVec.updateSubrange (← readReg R24) hi lo v)
  | 25 => writeReg R25 (Sail.BitVec.updateSubrange (← readReg R25) hi lo v)
  | 26 => writeReg R26 (Sail.BitVec.updateSubrange (← readReg R26) hi lo v)
  | 27 => writeReg R27 (Sail.BitVec.updateSubrange (← readReg R27) hi lo v)
  | 28 => writeReg R28 (Sail.BitVec.updateSubrange (← readReg R28) hi lo v)
  | 29 => writeReg R29 (Sail.BitVec.updateSubrange (← readReg R29) hi lo v)
  | _ => writeReg R30 (Sail.BitVec.updateSubrange (← readReg R30) hi lo v)

/-- Type quantifiers: n : Nat, 0 ≤ n ∧ n ≤ 30 -/
def write_gpr (n : Nat) (v : (BitVec 64)) : SailM Unit := do
  match n with
  | 0 => writeReg R0 v
  | 1 => writeReg R1 v
  | 2 => writeReg R2 v
  | 3 => writeReg R3 v
  | 4 => writeReg R4 v
  | 5 => writeReg R5 v
  | 6 => writeReg R6 v
  | 7 => writeReg R7 v
  | 8 => writeReg R8 v
  | 9 => writeReg R9 v
  | 10 => writeReg R10 v
  | 11 => writeReg R11 v
  | 12 => writeReg R12 v
  | 13 => writeReg R13 v
  | 14 => writeReg R14 v
  | 15 => writeReg R15 v
  | 16 => writeReg R16 v
  | 17 => writeReg R17 v
  | 18 => writeReg R18 v
  | 19 => writeReg R19 v
  | 20 => writeReg R20 v
  | 21 => writeReg R21 v
  | 22 => writeReg R22 v
  | 23 => writeReg R23 v
  | 24 => writeReg R24 v
  | 25 => writeReg R25 v
  | 26 => writeReg R26 v
  | 27 => writeReg R27 v
  | 28 => writeReg R28 v
  | 29 => writeReg R29 v
  | _ => writeReg R30 v

/-- Type quantifiers: n : Nat, 0 ≤ n ∧ n ≤ 30 -/
def get_R (n : Nat) : SailM (BitVec 64) := do
  (read_gpr n)

/-- Type quantifiers: n : Nat, 0 ≤ n ∧ n ≤ 30 -/
def set_R (n : Nat) (v : (BitVec 64)) : SailM Unit := do
  (write_gpr n v)

/-- Type quantifiers: n : Nat, lo : Nat, hi : Nat, 0 ≤ n ∧ n ≤ 30 ∧ 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 63 -/
def set_R_bits (n : Nat) (hi : Nat) (lo : Nat) (v : (BitVec (hi - lo + 1))) : SailM Unit := do
  (write_gpr_bits n hi lo v)

def undefined_BranchType (_ : Unit) : SailM BranchType := do
  (internal_pick [BranchType_DIRCALL, BranchType_INDCALL, BranchType_ERET, BranchType_DBGEXIT, BranchType_RET, BranchType_DIR, BranchType_INDIR, BranchType_EXCEPTION, BranchType_TMFAIL, BranchType_RESET, BranchType_UNKNOWN])

def undefined_Exception (_ : Unit) : SailM Exception := do
  (internal_pick [Exception_Uncategorized, Exception_WFxTrap, Exception_CP15RTTrap, Exception_CP15RRTTrap, Exception_CP14RTTrap, Exception_CP14DTTrap, Exception_CP14RRTTrap, Exception_AdvSIMDFPAccessTrap, Exception_FPIDTrap, Exception_LDST64BTrap, Exception_PACTrap, Exception_IllegalState, Exception_SupervisorCall, Exception_HypervisorCall, Exception_MonitorCall, Exception_SystemRegisterTrap, Exception_ERetTrap, Exception_InstructionAbort, Exception_PCAlignment, Exception_DataAbort, Exception_NV2DataAbort, Exception_PACFail, Exception_SPAlignment, Exception_FPTrappedException, Exception_SError, Exception_Breakpoint, Exception_SoftwareStep, Exception_Watchpoint, Exception_NV2Watchpoint, Exception_SoftwareBreakpoint, Exception_VectorCatch, Exception_IRQ, Exception_SVEAccessTrap, Exception_SMEAccessTrap, Exception_TSTARTAccessTrap, Exception_GPC, Exception_BranchTarget, Exception_MemCpyMemSet, Exception_GCSFail, Exception_SystemRegister128Trap, Exception_FIQ])

def undefined_ExceptionRecord (_ : Unit) : SailM ExceptionRecord := do
  (pure { exceptype := ← (do (undefined_Exception ()))
          syndrome := ← (do (undefined_bitvector 25))
          syndrome2 := ← (do (undefined_bitvector 24))
          paddress := ← (do (undefined_FullAddress ()))
          vaddress := ← (do (undefined_bitvector 64))
          ipavalid := ← (do (undefined_bool ()))
          pavalid := ← (do (undefined_bool ()))
          NS := ← (do (undefined_bitvector 1))
          ipaddress := ← (do (undefined_bitvector 56))
          trappedsyscallinst := ← (do (undefined_bool ())) })

def MAX_VL : Nat := 2048

def MAX_PL : Nat := 256

def undefined_FPCR_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_FPCR_Type (v : (BitVec 64)) : (BitVec 64) :=
  v

def undefined_FPSR_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_FPSR_Type (v : (BitVec 64)) : (BitVec 64) :=
  v

def undefined_ICC_PMR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_ICC_PMR_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v

def undefined_TMState (_ : Unit) : SailM TMState := do
  (pure { depth := ← (do (undefined_int ()))
          Rt := ← (do (undefined_int ()))
          nPC := ← (do (undefined_bitvector 64))
          X := ← (do (undefined_vector 31 (← (undefined_bitvector 64))))
          Z := ← (do (undefined_vector 32 (← (undefined_bitvector 2048))))
          P := ← (do (undefined_vector 16 (← (undefined_bitvector 256))))
          FFR := ← (do (undefined_bitvector 256))
          SP := ← (do (undefined_bitvector 64))
          FPCR := ← (do (undefined_bitvector 64))
          FPSR := ← (do (undefined_bitvector 64))
          ICC_PMR_EL1 := ← (do (undefined_bitvector 64))
          GCSPR_ELx := ← (do (undefined_bitvector 64))
          nzcv := ← (do (undefined_bitvector 4))
          D := ← (do (undefined_bitvector 1))
          A := ← (do (undefined_bitvector 1))
          I := ← (do (undefined_bitvector 1))
          F := ← (do (undefined_bitvector 1)) })

def undefined_TMFailure (_ : Unit) : SailM TMFailure := do
  (internal_pick [TMFailure_CNCL, TMFailure_DBG, TMFailure_ERR, TMFailure_NEST, TMFailure_SIZE, TMFailure_MEM, TMFailure_TRIVIAL, TMFailure_IMP])

def undefined_OpType (_ : Unit) : SailM OpType := do
  (internal_pick [OpType_Load, OpType_Store, OpType_LoadAtomic, OpType_Branch, OpType_Other])

def SPEAddrPosBranchTarget : Nat := 1

def SPEAddrPosPrevBranchTarget : Nat := 4

def DebugHalt_Breakpoint : (BitVec 6) := 0b000111#6

def DebugHalt_Step_Normal : (BitVec 6) := 0b011011#6

def DebugHalt_Step_Exclusive : (BitVec 6) := 0b011111#6

def DebugHalt_HaltInstruction : (BitVec 6) := 0b101111#6

def DebugHalt_ExceptionCatch : (BitVec 6) := 0b110111#6

def DebugHalt_Step_NoSyndrome : (BitVec 6) := 0b111011#6

def undefined___InstrEnc (_ : Unit) : SailM __InstrEnc := do
  (internal_pick [__A64, __A32, __T16, __T32])

def CFG_MPAM_none : (BitVec 4) := 0b0000#4

def CFG_MPAM_frac_none : (BitVec 4) := 0b0000#4

def undefined_HCR_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_HCR_EL2_Type_AMO (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)

def _get_HCR_Type_AMO (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)

def _get_HCR_EL2_Type_E2H (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 34 34)

def _get_HCR_EL2_Type_FMO (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _get_HCR_Type_FMO (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _get_HCR_EL2_Type_IMO (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)

def _get_HCR_Type_IMO (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)

def _get_HCR_EL2_Type_NV (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 42 42)

def _get_HCR_EL2_Type_NV1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 43 43)

def _get_HCR_EL2_Type_NV2 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 45 45)

def _get_HCR_EL2_Type_RW (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 31 31)

def _get_SCR_EL3_Type_RW (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 10 10)

def _get_HCR_EL2_Type_TGE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 27 27)

def _get_HCR_Type_TGE (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 27 27)

def HaveAArch64 (_ : Unit) : SailM Bool := do
  ((((IsFeatureImplemented FEAT_AA64EL0) <||> (do
    (IsFeatureImplemented FEAT_AA64EL1))) <||> (do
    (IsFeatureImplemented FEAT_AA64EL2))) <||> (do
    (IsFeatureImplemented FEAT_AA64EL3)))

def HaveSecureEL2Ext (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_SEL2)

def HaveVirtHostExt (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_VHE)

def undefined_SCR_EL3_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_SCR_EL3_Type_EEL2 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 18 18)

def _get_SCR_EL3_Type_NMEA (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 20 20)

def _get_SCR_EL3_Type_NSE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 62 62)

def HaveAArch32EL (el : (BitVec 2)) : Bool :=
  (el == EL0)

def HaveEL (el : (BitVec 2)) : Bool :=
  true

/-- Type quantifiers: k_secure : Bool -/
def ELStateUsingAArch32K (el : (BitVec 2)) (secure : Bool) : SailM (Bool × Bool) := do
  if ((! (HaveAArch32EL el)) : Bool)
  then (pure (true, false))
  else
  (do
  if ((secure && (el == EL2)) : Bool)
  then (pure (true, false))
  else
  (do
  if ((! (← (HaveAArch64 ()))) : Bool)
  then (pure (true, true))
  else
    (do
      let aarch32 ← (( do (__UNKNOWN_boolean ()) ) : SailM Bool )
      let known : Bool := true
      let aarch32_below_el3 ← (( do (((pure (HaveEL EL3)) <&&> (do (((pure (! secure)) <||> (do (pure (! (← (HaveSecureEL2Ext ())))))) <||> (do (pure ((_get_SCR_EL3_Type_EEL2 (← readReg SCR_EL3)) == 0#1)))))) <&&> (do (pure ((_get_SCR_EL3_Type_RW (← readReg SCR_EL3)) == 0#1)))) ) : SailM Bool )
      let aarch32_at_el1 ← (( do ((pure aarch32_below_el3) <||> (do ((((pure (HaveEL EL2)) <&&> (do ((pure (! secure)) <||> (do ((HaveSecureEL2Ext ()) <&&> (do (pure ((_get_SCR_EL3_Type_EEL2 (← readReg SCR_EL3)) == 1#1)))))))) <&&> (do (pure (! (←((HaveVirtHostExt ()) <&&> (do (pure (((_get_HCR_EL2_Type_E2H (← readReg HCR_EL2)) +++ (_get_HCR_EL2_Type_TGE (← readReg HCR_EL2))) == 0b11#2))))))))) <&&> (do (pure ((_get_HCR_EL2_Type_RW (← readReg HCR_EL2)) == 0#1)))))) ) : SailM Bool )
      let (aarch32, known) ← (( do
        if (((el == EL0) && (! aarch32_at_el1)) : Bool)
        then
          (do
            let (aarch32, known) ← (( do
              if (((← readReg PSTATE).EL == EL0) : Bool)
              then
                (do
                  let aarch32 ← do (pure ((← readReg PSTATE).nRW == 1#1))
                  (pure (aarch32, known)))
              else
                (let known : Bool := false
                (pure (aarch32, known))) ) : SailM (Bool × Bool) )
            (pure (aarch32, known)))
        else
          (let aarch32 : Bool := ((aarch32_below_el3 && (el != EL3)) || (aarch32_at_el1 && ((el == EL1) || (el == EL0))))
          (pure (aarch32, known))) ) : SailM (Bool × Bool) )
      let aarch32 ← (( do
        if ((! known) : Bool)
        then (do (__UNKNOWN_boolean ()))
        else (pure aarch32) ) : SailM Bool )
      (pure (known, aarch32)))))

/-- Type quantifiers: k_secure : Bool -/
def ELStateUsingAArch32 (el : (BitVec 2)) (secure : Bool) : SailM Bool := do
  let aarch32 ← (( do (undefined_bool ()) ) : SailM Bool )
  let known ← (( do (undefined_bool ()) ) : SailM Bool )
  let (aarch32, known) ← (( do
    let (tup__0, tup__1) ← do (ELStateUsingAArch32K el secure)
    let known : Bool := tup__0
    let aarch32 : Bool := tup__1
    (pure (aarch32, known)) ) : SailM (Bool × Bool) )
  sail_assert known "src/v8_base.sail:3453.16-3453.17"
  (pure aarch32)

def undefined_SCR_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def _get_SCR_Type_AW (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)

def _get_SCR_Type_FW (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)

def SCR_GEN_read (_ : Unit) : SailM (BitVec 64) := do
  sail_assert (HaveEL EL3) "src/v8_base.sail:3479.22-3479.23"
  let r ← (( do (undefined_bitvector 64) ) : SailM (BitVec 64) )
  let r ← (( do
    if ((! (← (HaveAArch64 ()))) : Bool)
    then (do (pure (Sail.BitVec.zeroExtend (← readReg SCR) 64)))
    else (do readReg SCR_EL3) ) : SailM (BitVec 64) )
  (pure (Mk_SCRType r))

def HaveStatisticalProfilingv1p2 (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_SPEv1p2)

def HighestEL (_ : Unit) : (BitVec 2) :=
  if ((HaveEL EL3) : Bool)
  then EL3
  else
  (if ((HaveEL EL2) : Bool)
  then EL2
  else EL1)

def HasArchVersion (version : ArchVersion) : Bool :=
  true

def ImpDefBool (x : String) : SailM Bool := do
  if ((x == "the PE resets into EL2 or EL3") : Bool)
  then (pure ((EL2 == (HighestEL ())) || (EL3 == (HighestEL ()))))
  else
  (do
  if ((x == "the PE resets into EL1") : Bool)
  then (pure (EL1 == (HighestEL ())))
  else
  (do
  if ((x == "the PE resets into EL2") : Bool)
  then (pure (EL2 == (HighestEL ())))
  else
  (do
  if ((x == "the PE resets into EL3") : Bool)
  then (pure (EL3 == (HighestEL ())))
  else
  (do
  if ((x == "IMPLEMENTED_ITD") : Bool)
  then (pure true)
  else
  (do
  if ((x == "IMPLEMENTED_CP15BEN") : Bool)
  then (pure true)
  else
  (do
  if ((x == "in a system that supports only a single Security state") : Bool)
  then (pure false)
  else
  (do
  if ((x == "access is Secure, in a system that supports two Security states") : Bool)
  then (pure false)
  else
  (do
  if ((x == "GICD_CTLR.DS==0, Secure access") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Has FP16 extension") : Bool)
  then readReg FEAT_FP16_IMPLEMENTED
  else
  (do
  if ((x == "Edge-triggered SError") : Bool)
  then (pure false)
  else
  (do
  if ((x == "AMEVCNTR1[m] is fixed") : Bool)
  then (pure false)
  else
  (do
  if ((x == "AMEVCNTR1_EL0[m] is fixed") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Has LRCPC3 support") : Bool)
  then (pure true)
  else
  (do
  if ((x == "accessed from EL0") : Bool)
  then (pure ((← readReg PSTATE).EL == EL0))
  else
  (do
  if ((x == "Highest EL using AArch64") : Bool)
  then (pure (! (← readReg __highest_el_aarch32)))
  else
  (do
  if ((x == "PE can reset into AArch64 state") : Bool)
  then (pure true)
  else
  (do
  if ((x == "PE can reset into AArch32 state") : Bool)
  then (pure true)
  else
  (do
  if ((x == "IMPLEMENTED_FPSCR.LEN,STRIDE as RAZ") : Bool)
  then (pure false)
  else
  (do
  if ((x == "System register access to the PE Trace Unit registers is implemented") : Bool)
  then (pure true)
  else
  (do
  if ((x == "AArch32 floating-point is implemented") : Bool)
  then (pure true)
  else
  (do
  if ((x == "the implementation includes a PMU event export bus") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Edge-triggered SError") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Support trapping of floating-point exceptions") : Bool)
  then (pure true)
  else
  (do
  if ((x == "IMPLEMENTED_trapping of floating-point exceptions") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has 16-bit VMID") : Bool)
  then readReg FEAT_VMID16_IMPLEMENTED
  else
  (do
  if ((x == "DC_ZVA tag fault reported with lowest faulting address") : Bool)
  then (pure true)
  else
  (do
  if ((x == "When PoC is before any level of cache, data cache maintenance operations are NOP") : Bool)
  then (pure false)
  else
  (do
  if ((x == "DCIMVAC generates watchpoint") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Trapped by MDCR_EL2.TDOSA") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Trapped by MDCR_EL3.TDOSA") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Trapped by HDCR.TDOSA") : Bool)
  then (pure true)
  else
  (do
  if ((x == "EL3 trap priority when SDD == '1'") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Address Size Fault on LPA descriptor bits [15:12]") : Bool)
  then (pure true)
  else
  (do
  if ((x == "ID_MMFR5_EL1 trapped by HCR_EL2.TID3") : Bool)
  then (pure true)
  else
  (do
  if ((x == "ID_MMFR5 trapped by HCR.TID3") : Bool)
  then (pure true)
  else
  (do
  if ((x == "ID_MMFR5 trapped by HCR_EL2.TID3") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has Trace Architecture functionality") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Reserved Control Space Supported") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Reserved Control Space Traps Supported") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Reserved Control Space EL0 Trapped") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Illegal Execution State on return to AArch32") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Floating-Point Traps Information") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Condition valid for trapped T32") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Translation fault on misprogrammed contiguous bit") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Virtual SError syndrome valid") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Have CRC extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Report I-cache maintenance fault in IFSR") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Permission fault on EL0 IC_IVAU execution") : Bool)
  then (pure false)
  else
  (do
  if ((x == "UNDEF unallocated CP15 access at EL0") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Align PC on illegal exception return") : Bool)
  then (pure true)
  else
  (do
  if ((x == "EL from SPSR on illegal exception return") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Has SHA1 Crypto instructions") : Bool)
  then readReg FEAT_SHA1_IMPLEMENTED
  else
  (do
  if ((x == "Has SHA256 Crypto instructions") : Bool)
  then readReg FEAT_SHA256_IMPLEMENTED
  else
  (do
  if ((x == "Has 128-bit form of PMULL instructions") : Bool)
  then (readReg FEAT_AES_IMPLEMENTED <&&> (do readReg FEAT_PMULL_IMPLEMENTED))
  else
  (do
  if ((x == "vector instructions set TFV to 1") : Bool)
  then (pure true)
  else
  (do
  if ((x == "JOSCR UNDEFINED at EL0") : Bool)
  then (pure true)
  else
  (do
  if ((x == "JMCR UNDEFINED at EL0") : Bool)
  then (pure true)
  else
  (do
  if ((x == "JIDR UNDEFINED at EL0") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has accumulate FP16 product into FP32 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has Dot Product extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has SHA512 Crypto instructions") : Bool)
  then readReg FEAT_SHA512_IMPLEMENTED
  else
  (do
  if ((x == "Has SHA3 Crypto instructions") : Bool)
  then readReg FEAT_SHA3_IMPLEMENTED
  else
  (do
  if ((x == "Has SM3 Crypto instructions") : Bool)
  then readReg FEAT_SM3_IMPLEMENTED
  else
  (do
  if ((x == "Has SM4 Crypto instructions") : Bool)
  then readReg FEAT_SM4_IMPLEMENTED
  else
  (do
  if ((x == "CPY* instructions use Option A") : Bool)
  then readReg __cpy_mops_option_a_supported
  else
  (do
  if ((x == "CPYF* instructions use Option A") : Bool)
  then readReg __cpyf_mops_option_a_supported
  else
  (do
  if ((x == "SET* instructions use Option A") : Bool)
  then readReg __set_mops_option_a_supported
  else
  (do
  if ((x == "SETG* instructions use Option A") : Bool)
  then readReg __setg_mops_option_a_supported
  else
  (do
  if ((x == "Has PMUv3 threshold extension") : Bool)
  then readReg FEAT_PMUv3_TH_IMPLEMENTED
  else
  (do
  if ((x == "Has PMUv3 fixed-function instruction counter") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has Flag manipulate extension") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Has Nested Virtualization") : Bool)
  then readReg FEAT_NV_IMPLEMENTED
  else
  (do
  if ((x == "Has support for Enhanced Nested Virtualization") : Bool)
  then readReg FEAT_NV2_IMPLEMENTED
  else
  (do
  if ((x == "BBM level 1 or 2 support nT bit causes Translation Fault") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Apply effective shareability at stage 1") : Bool)
  then readReg __apply_effective_shareability
  else
  (do
  if ((x == "Has MPAM extension") : Bool)
  then readReg FEAT_MPAM_IMPLEMENTED
  else
  (do
  if ((x == "Has enhanced MPAMv0p1 extension") : Bool)
  then ((pure ((← readReg __mpam_major) == 0b0000#4)) <&&> (do (pure ((← readReg __mpam_frac) == 0b0001#4))))
  else
  (do
  if ((x == "Has enhanced MPAMv1p1 extension") : Bool)
  then ((pure ((← readReg __mpam_major) == 0b0001#4)) <&&> (do (pure ((← readReg __mpam_frac) == 0b0001#4))))
  else
  (do
  if ((x == "Has EMPAM SDEFLT") : Bool)
  then readReg __empam_sdeflt_implemented
  else
  (do
  if ((x == "Has EMPAM FORCE_NS") : Bool)
  then readReg __empam_force_ns_implemented
  else
  (do
  if ((x == "EMPAM FORCE_NS is RAO") : Bool)
  then readReg __empam_force_ns_RAO
  else
  (do
  if ((x == "Has EMPAM TIDR") : Bool)
  then readReg __empam_tidr_implemented
  else
  (do
  if ((x == "Has AArch32 hierarchical permission disables") : Bool)
  then readReg FEAT_AA32HPD_IMPLEMENTED
  else
  (do
  if ((x == "Has enhanced PAC functionality") : Bool)
  then readReg FEAT_EPAC_IMPLEMENTED
  else
  (do
  if ((x == "Has enhanced PAC 2 functionality") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has FPAC functionality") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has FPAC Combined functionality") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has MTE extension") : Bool)
  then (pure ((BitVec.toNat (← readReg __mte_implemented)) == (BitVec.toNat 0b0001#4)))
  else
  (do
  if ((x == "Has MTE2 extension") : Bool)
  then (pure ((BitVec.toNat (← readReg __mte_implemented)) == (BitVec.toNat 0b0010#4)))
  else
  (do
  if ((x == "Has MTE Asynchronous Faulting extension") : Bool)
  then readReg FEAT_MTE4_IMPLEMENTED
  else
  (do
  if ((x == "Has Store-only Tag Checking support") : Bool)
  then readReg FEAT_MTE_STORE_ONLY_IMPLEMENTED
  else
  (do
  if ((x == "Has CLRBHB instruction") : Bool)
  then readReg FEAT_CLRBHB_IMPLEMENTED
  else
  (do
  if ((x == "SPE PAT for tag unchecked access zero") : Bool)
  then (pure true)
  else
  (do
  if ((x == "SPE non-tbi tag is zero") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has AArch64 DGH extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has Performance Monitors extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has RNG extension") : Bool)
  then readReg FEAT_RNG_IMPLEMENTED
  else
  (do
  if ((x == "Has Small Translation Table extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Secure-only implementation") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Non-secure only implementation") : Bool)
  then (pure false)
  else
  (do
  if ((x == "OS Double Lock is implemented") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Have Common Short Sequence Compression instructions extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SVE ISA") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SVE FP32 Matrix Multiply extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SVE FP64 Matrix Multiply extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SVE2 AES extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SVE2 128 bit PMULL extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SVE2 SHA3 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SVE2 SHA256 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SVE2 SHA512 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SVE2 SM4 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SVE2 SM3 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SVE2GF  extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SVE2.1 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SME extension") : Bool)
  then readReg FEAT_SME_IMPLEMENTED
  else
  (do
  if ((x == "SME only") : Bool)
  then readReg __sme_only
  else
  (do
  if ((x == "Has SME priority control") : Bool)
  then readReg __has_sme_priority_control
  else
  (do
  if ((x == "Have SME FA64 extension") : Bool)
  then readReg FEAT_SME_FA64_IMPLEMENTED
  else
  (do
  if ((x == "No tag checking of SME LDR & STR instructions") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Shared SMCU") : Bool)
  then (pure true)
  else
  (do
  if ((x == "MPAMSM_EL1 label precedence") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have EBF16 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SME2 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SME2.1 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SME2.1 half-precision floating-point instructions") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have non-widening BFloat16 instructions") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has Transactional Memory extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Memory Region does not support Transactional access") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Has AArch64 BFloat16 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has TWED extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has AArch32 BFloat16 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has AArch64 Int8 Mat Mul extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has AArch32 Int8 Mat Mul extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "ID_MMFR4_EL1 trapped by HCR_EL2.TID3") : Bool)
  then (pure true)
  else
  (do
  if ((x == "ID_ISAR6_EL1 trapped by HCR_EL2.TID3") : Bool)
  then (pure true)
  else
  (do
  if ((x == "ID_AA64MMFR4_EL1 trapped by HCR_EL2.TID3") : Bool)
  then (pure true)
  else
  (do
  if ((x == "ID_AA64SMFR0_EL1 trapped by HCR_EL2.TID3") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has Branch Record Buffer Extension") : Bool)
  then readReg FEAT_BRBE_IMPLEMENTED
  else
  (do
  if ((x == "ISB generates Branch records") : Bool)
  then readReg __isb_is_branch
  else
  (do
  if ((x == "Has BRBEv1p1 extension") : Bool)
  then readReg FEAT_BRBEv1p1_IMPLEMENTED
  else
  (do
  if ((x == "ID_AA64ZFR0_EL1 trapped by HCR_EL2.TID3") : Bool)
  then (pure true)
  else
  (do
  if ((x == "ID_DFR1_EL1 trapped by HCR_EL2.TID3") : Bool)
  then (pure true)
  else
  (do
  if ((x == "ID_DFR1 trapped by HCR.TID3") : Bool)
  then (pure true)
  else
  (do
  if ((x == "ID_PFR2_EL1 trapped by HCR_EL2.TID3") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Unallocated encodings trapped by HCR_EL2.TID3") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Report abort using Long-descriptor format") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Fault on TxSZ value above maximum") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Fault on TxSZ value below minimum") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Has 52-bit IPA and PA support") : Bool)
  then readReg FEAT_LPA2_IMPLEMENTED
  else
  (do
  if ((x == "Has 56-bit PA support") : Bool)
  then readReg FEAT_D128_IMPLEMENTED
  else
  (do
  if ((x == "Has 56-bit VA support") : Bool)
  then readReg FEAT_LVA3_IMPLEMENTED
  else
  (do
  if ((x == "Has 128-bit Descriptor support") : Bool)
  then readReg FEAT_D128_IMPLEMENTED
  else
  (do
  if ((x == "Has S1 Permission Indirection support") : Bool)
  then readReg FEAT_S1PIE_IMPLEMENTED
  else
  (do
  if ((x == "Has S1 Permission Overlay support") : Bool)
  then readReg FEAT_S1POE_IMPLEMENTED
  else
  (do
  if ((x == "Has S2 Permission Indirection support") : Bool)
  then readReg FEAT_S2PIE_IMPLEMENTED
  else
  (do
  if ((x == "Has S2 Permission Overlay support") : Bool)
  then readReg FEAT_S2POE_IMPLEMENTED
  else
  (do
  if ((x == "Has Translation Hardening Extension") : Bool)
  then readReg FEAT_THE_IMPLEMENTED
  else
  (do
  if ((x == "Has LSE128") : Bool)
  then readReg FEAT_LSE128_IMPLEMENTED
  else
  (do
  if ((x == "Has SysReg128") : Bool)
  then readReg FEAT_SYSREG128_IMPLEMENTED
  else
  (do
  if ((x == "Has SysInstr128") : Bool)
  then readReg FEAT_SYSINSTR128_IMPLEMENTED
  else
  (do
  if ((x == "Arch has TCR2") : Bool)
  then readReg FEAT_TCR2_IMPLEMENTED
  else
  (do
  if ((x == "Arch has SCTLR2") : Bool)
  then readReg FEAT_SCTLR2_IMPLEMENTED
  else
  (do
  if ((x == "Has 4K Translation Granule") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has 16K Translation Granule") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has 64K Translation Granule") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has Stage 2 4K Translation Granule") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has Stage 2 16K Translation Granule") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has Stage 2 64K Translation Granule") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has PAN3 extension") : Bool)
  then readReg FEAT_PAN3_IMPLEMENTED
  else
  (do
  if ((x == "SCR_EL3.SIF affects EPAN") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Has MTE3 extension") : Bool)
  then readReg FEAT_MTE3_IMPLEMENTED
  else
  (do
  if ((x == "Has MTE Asymmetric Faults extension") : Bool)
  then readReg FEAT_MTE4_IMPLEMENTED
  else
  (do
  if ((x == "Has MTE tag access permission extension") : Bool)
  then readReg FEAT_MTE_PERM_IMPLEMENTED
  else
  (do
  if ((x == "Has Load Store 64-Byte instruction support") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Memory location supports ST64B and LD64B") : Bool)
  then readReg FEAT_LS64_IMPLEMENTED
  else
  (do
  if ((x == "Has Store 64-Byte with return instruction support") : Bool)
  then readReg FEAT_LS64_V_IMPLEMENTED
  else
  (do
  if ((x == "Has Store 64-Byte EL0 with return instruction support") : Bool)
  then readReg FEAT_LS64_ACCDATA_IMPLEMENTED
  else
  (do
  if ((x == "Has increased Reciprocal Estimate and Square Root Estimate precision support") : Bool)
  then readReg __feat_rpres
  else
  (do
  if ((x == "Has SPEv1p1 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "SPE SyncExternal as SError") : Bool)
  then (pure false)
  else
  (do
  if ((x == "SPE async External abort") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Has Implicit Error Synchronization Barrier before Exception") : Bool)
  then (pure false)
  else
  (do
  if ((x == "SPE TTW fault External abort") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has SPEv1p2 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "event [x] is not implemented, or filtering on event [x] is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 63 is not implemented, or filtering on event 63 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 62 is not implemented, or filtering on event 62 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 61 is not implemented, or filtering on event 61 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 60 is not implemented, or filtering on event 60 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 59 is not implemented, or filtering on event 59 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 58 is not implemented, or filtering on event 58 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 57 is not implemented, or filtering on event 57 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 56 is not implemented, or filtering on event 56 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 55 is not implemented, or filtering on event 55 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 54 is not implemented, or filtering on event 54 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 53 is not implemented, or filtering on event 53 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 52 is not implemented, or filtering on event 52 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 51 is not implemented, or filtering on event 51 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 50 is not implemented, or filtering on event 50 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 49 is not implemented, or filtering on event 49 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 48 is not implemented, or filtering on event 48 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 31 is not implemented, or filtering on event 31 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 30 is not implemented, or filtering on event 30 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 29 is not implemented, or filtering on event 29 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 28 is not implemented, or filtering on event 28 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 27 is not implemented, or filtering on event 27 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 26 is not implemented, or filtering on event 26 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 25 is not implemented, or filtering on event 25 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 24 is not implemented, or filtering on event 24 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 23 is not implemented, or filtering on event 23 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 22 is not implemented, or filtering on event 22 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 21 is not implemented, or filtering on event 21 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 20 is not implemented, or filtering on event 20 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 19 is not implemented, or filtering on event 19 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 18 is not implemented, or filtering on event 18 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 17 is not implemented, or filtering on event 17 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 16 is not implemented, or filtering on event 16 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 15 is not implemented, or filtering on event 15 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 14 is not implemented, or filtering on event 14 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 13 is not implemented, or filtering on event 13 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 12 is not implemented, or filtering on event 12 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "SPE get prev br if not br") : Bool)
  then (pure false)
  else
  (do
  if ((x == "SPE prev br on eret") : Bool)
  then (pure false)
  else
  (do
  if ((x == "SPE prev br on isb") : Bool)
  then (pure false)
  else
  (do
  if ((x == "SPE prev br on exception") : Bool)
  then (pure false)
  else
  (do
  if ((x == "SPE 16bit counters") : Bool)
  then (HaveStatisticalProfilingv1p2 ())
  else
  (do
  if ((x == "filtering on event 2 is optionally supported") : Bool)
  then (pure true)
  else
  (do
  if ((x == "filtering on event 4 is optionally supported") : Bool)
  then (pure true)
  else
  (do
  if ((x == "filtering on event 8 is optionally supported") : Bool)
  then (pure true)
  else
  (do
  if ((x == "filtering on event 9 is optionally supported") : Bool)
  then (pure true)
  else
  (do
  if ((x == "filtering on event 10 is optionally supported") : Bool)
  then (pure true)
  else
  (do
  if ((x == "event 8 is implemented") : Bool)
  then (pure true)
  else
  (do
  if ((x == "event 9 is implemented") : Bool)
  then (pure true)
  else
  (do
  if ((x == "event 10 is implemented") : Bool)
  then (pure true)
  else
  (do
  if ((x == "event 19 is implemented") : Bool)
  then (pure true)
  else
  (do
  if ((x == "event 20 is implemented") : Bool)
  then (pure true)
  else
  (do
  if ((x == "event 21 is implemented") : Bool)
  then (pure true)
  else
  (do
  if ((x == "event 22 is implemented") : Bool)
  then (pure true)
  else
  (do
  if ((x == "event 23 is implemented") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has SPEv1p4 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has SPE_FDS extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has RME extension") : Bool)
  then readReg FEAT_RME_IMPLEMENTED
  else
  (do
  if ((x == "GPC Fault on DC operations") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Realm EL2&0 regime affects EPAN") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Has feature WFxT") : Bool)
  then readReg FEAT_WFxT_IMPLEMENTED
  else
  (do
  if ((x == "Has large 52-bit PA/IPA support") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has Enhanced Counter Virtualization extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has large 52-bit VA support") : Bool)
  then (pure true)
  else
  (do
  if ((x == "the PE supports sampling of speculative instructions") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Debug has Software Lock") : Bool)
  then (pure (! (HasArchVersion v8Ap4)))
  else
  (do
  if ((x == "External abort signaled in-band synchronously") : Bool)
  then (pure true)
  else
  (do
  if ((x == "PMU has Software Lock") : Bool)
  then (pure false)
  else
  (do
  if ((x == "CTI has Software Lock") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Has PAC QARMA3 functionality") : Bool)
  then readReg FEAT_PACQARMA3_IMPLEMENTED
  else
  (do
  if ((x == "Has PAC QARMA5 functionality") : Bool)
  then readReg FEAT_PACQARMA5_IMPLEMENTED
  else
  (do
  if ((x == "Has PAC IMP functionality") : Bool)
  then (pure (! (←(readReg FEAT_PACQARMA3_IMPLEMENTED <||> (do readReg FEAT_PACQARMA5_IMPLEMENTED)))))
  else
  (do
  if ((x == "Has PAC QARMA3 Auth functionality") : Bool)
  then readReg FEAT_PACQARMA3_IMPLEMENTED
  else
  (do
  if ((x == "Has PAC QARMA3 Generic functionality") : Bool)
  then readReg FEAT_PACQARMA3_IMPLEMENTED
  else
  (do
  if ((x == "Has PAC QARMA5 Auth functionality") : Bool)
  then readReg FEAT_PACQARMA5_IMPLEMENTED
  else
  (do
  if ((x == "Has PAC QARMA5 Generic functionality") : Bool)
  then readReg FEAT_PACQARMA5_IMPLEMENTED
  else
  (do
  if ((x == "Has PAC IMPDEF Auth functionality") : Bool)
  then readReg FEAT_PACIMP_IMPLEMENTED
  else
  (do
  if ((x == "Has PAC IMPDEF Generic functionality") : Bool)
  then readReg FEAT_PACIMP_IMPLEMENTED
  else
  (do
  if ((x == "Bit 55 determines the size of the PAC field") : Bool)
  then readReg FEAT_CONSTPACFIELD_IMPLEMENTED
  else
  (do
  if ((x == "FEAT_LSE2: access is atomic") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Has Generic Counter Scaling support") : Bool)
  then readReg FEAT_CNTSC_IMPLEMENTED
  else
  (do
  if ((x == "No tag checking of SIMD&FP loads and stores in Streaming SVE mode") : Bool)
  then (pure false)
  else
  (do
  if ((x == "No tag checking of ZA loads and stores") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Has MTE4 extension") : Bool)
  then readReg FEAT_MTE4_IMPLEMENTED
  else
  (do
  if ((x == "Has Canonical Tag Checking support") : Bool)
  then readReg FEAT_MTE_CANONICAL_TAGS_IMPLEMENTED
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 0") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 1") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 2") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 3") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 4") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 5") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 6") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 7") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 8") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 9") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 10") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 11") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 12") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 13") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 14") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 15") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 0") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 1") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 2") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 3") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 4") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 5") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 6") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 7") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 8") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 9") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 10") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 11") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 12") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 13") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 14") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 15") : Bool)
  then (pure true)
  else
  (do
  if ((x == "No fault generated for DC operations if PoC is before any level of cache") : Bool)
  then (pure false)
  else
  (do
  if ((x == "No fault generated for DC operations if PoU is before any level of cache") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Generate access flag fault on IC/DC operations") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Generate translation fault on IC operations") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Generate access flag fault on IC operations") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Generate address size fault on IC operations") : Bool)
  then (pure true)
  else
  (do
  if ((x == "IC_IVAU generates Permission fault at EL0 without read permission") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Instruction Cache needs translation") : Bool)
  then (pure true)
  else
  (do
  if ((x == "reset into AArch32") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Memory system does not supports PoP") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Memory system does not supports PoDP") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Arch has AIE") : Bool)
  then (pure true)
  else
  (do
  if ((x == "read") : Bool)
  then (pure true)
  else
  (do
  if ((x == "written") : Bool)
  then (pure true)
  else
  (do
  if ((x == "PFAR_ELx is valid") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Apply granule protection check on DC to PoE") : Bool)
  then (pure false)
  else
  (do
  if ((x == "IMPLEMENTED_trapping of Input Denormal floating-point exceptions") : Bool)
  then (pure true)
  else
  (do
  if ((x == "IMPLEMENTED_trapping of Inexact floating-point exceptions") : Bool)
  then (pure true)
  else
  (do
  if ((x == "IMPLEMENTED_trapping of Underflow floating-point exceptions") : Bool)
  then (pure true)
  else
  (do
  if ((x == "IMPLEMENTED_trapping of Overflow floating-point exceptions") : Bool)
  then (pure true)
  else
  (do
  if ((x == "IMPLEMENTED_trapping of Divide by Zero floating-point exceptions") : Bool)
  then (pure true)
  else
  (do
  if ((x == "IMPLEMENTED_trapping of Invalid Operation floating-point exceptions") : Bool)
  then (pure true)
  else
    (do
      let _ : Unit := (print_endline (String.append x "is an unrecognized IMPLEMENTATION_DEFINED boolean"))
      sail_assert false "src/impdefs.sail:694.20-694.21"
      throw Error.Exit))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def __IMPDEF_boolean (x : String) : SailM Bool := do
  (ImpDefBool x)

def IsSecureBelowEL3 (_ : Unit) : SailM Bool := do
  if ((HaveEL EL3) : Bool)
  then (pure ((_get_SCRType_NS (← (SCR_GEN_read ()))) == 0#1))
  else
  (do
  if ((←((pure (HaveEL EL2)) <&&> (do
       ((pure (! (← (HaveSecureEL2Ext ())))) <||> (do
         (pure (! (← (HaveAArch64 ()))))))))) : Bool)
  then (pure false)
  else (__IMPDEF_boolean "Secure-only implementation"))

def ELUsingAArch32 (el : (BitVec 2)) : SailM Bool := do
  (ELStateUsingAArch32 el (← (IsSecureBelowEL3 ())))

def __get_FPCR (value_name : (BitVec 64)) : SailM (BitVec 64) := do
  let tmp : FPCR_Type := value_name
  let tmp : FPCR_Type := (Mk_FPCR_Type (tmp &&& (Complement.complement 0xFFFFFFFFF80040F8#64)))
  let tmp ← (( do
    if ((! (← (__IMPDEF_boolean "IMPLEMENTED_trapping of Invalid Operation floating-point exceptions"))) : Bool)
    then (pure (Mk_FPCR_Type (tmp &&& (Complement.complement (Sail.BitVec.zeroExtend 0x100#12 64)))))
    else (pure tmp) ) : SailM (BitVec 64) )
  let tmp ← (( do
    if ((! (← (__IMPDEF_boolean "IMPLEMENTED_trapping of Divide by Zero floating-point exceptions"))) : Bool)
    then (pure (Mk_FPCR_Type (tmp &&& (Complement.complement (Sail.BitVec.zeroExtend 0x200#12 64)))))
    else (pure tmp) ) : SailM (BitVec 64) )
  let tmp ← (( do
    if ((! (← (__IMPDEF_boolean "IMPLEMENTED_trapping of Overflow floating-point exceptions"))) : Bool)
    then (pure (Mk_FPCR_Type (tmp &&& (Complement.complement (Sail.BitVec.zeroExtend 0x400#12 64)))))
    else (pure tmp) ) : SailM (BitVec 64) )
  let tmp ← (( do
    if ((! (← (__IMPDEF_boolean "IMPLEMENTED_trapping of Underflow floating-point exceptions"))) : Bool)
    then (pure (Mk_FPCR_Type (tmp &&& (Complement.complement (Sail.BitVec.zeroExtend 0x800#12 64)))))
    else (pure tmp) ) : SailM (BitVec 64) )
  let tmp ← (( do
    if ((! (← (__IMPDEF_boolean "IMPLEMENTED_trapping of Inexact floating-point exceptions"))) : Bool)
    then (pure (Mk_FPCR_Type (tmp &&& (Complement.complement (Sail.BitVec.zeroExtend 0x1000#16 64)))))
    else (pure tmp) ) : SailM (BitVec 64) )
  let tmp ← (( do
    if ((! (← (__IMPDEF_boolean "IMPLEMENTED_trapping of Input Denormal floating-point exceptions"))) : Bool)
    then (pure (Mk_FPCR_Type (tmp &&& (Complement.complement (Sail.BitVec.zeroExtend 0x8000#16 64)))))
    else (pure tmp) ) : SailM (BitVec 64) )
  if ((← (__IMPDEF_boolean "IMPLEMENTED_FPSCR.LEN,STRIDE as RAZ")) : Bool)
  then (pure (Mk_FPCR_Type (tmp &&& (Complement.complement (Sail.BitVec.zeroExtend 0x370000#24 64)))))
  else (pure tmp)

def FPCR_read (_ : Unit) : SailM (BitVec 64) := do
  let r ← (( do (__get_FPCR (← readReg FPCR)) ) : SailM (BitVec 64) )
  (pure (Mk_FPCRType r))

def undefined_FPSCR_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def Mk_FPSCR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v

def _update_FPSCR_Type_UFC (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 3 3 x)

def FPSCR_read__1 (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _FPSCR ) : SailM FPSCR_Type )
  let r ← do (pure (Sail.BitVec.updateSubrange r 31 27 (BitVec.slice (← readReg FPSR) 27 5)))
  let r ← do (pure (BitVec.update r 7 (Bit (BitVec.slice (← readReg FPSR) 7 1))))
  let r ← do (pure (Sail.BitVec.updateSubrange r 4 0 (BitVec.slice (← readReg FPSR) 0 5)))
  let r ← do (pure (Sail.BitVec.updateSubrange r 26 15 (BitVec.slice (← readReg FPCR) 15 12)))
  (pure (Sail.BitVec.updateSubrange r 12 8 (BitVec.slice (← readReg FPCR) 8 5)))

def undefined_CTR_EL0_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_CTR_EL0_Type_DminLine (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 19 16)

def getNumBreakpoints (_ : Unit) : SailM Int := do
  (__UNKNOWN_integer ())

def getNumCtxBreakpoints (_ : Unit) : SailM Int := do
  (__UNKNOWN_integer ())

def getNumWatchpoints (_ : Unit) : SailM Int := do
  (__UNKNOWN_integer ())

def ImpDefInt (x : String) : SailM Int := do
  if ((x == "Number of breakpoints") : Bool)
  then (getNumBreakpoints ())
  else
  (do
  if ((x == "Number of watchpoints") : Bool)
  then (getNumWatchpoints ())
  else
  (do
  if ((x == "Number of event counters") : Bool)
  then readReg NUM_PMU_COUNTERS
  else
  (do
  if ((x == "Number of context-aware breakpoints") : Bool)
  then (getNumCtxBreakpoints ())
  else
  (do
  if ((x == "Max implemented VL") : Bool)
  then readReg __max_implemented_sveveclen
  else
  (do
  if ((x == "Maximum bytes used in a single block of a copy") : Bool)
  then (pure 1)
  else
  (do
  if ((x == "Number of BRB records") : Bool)
  then readReg NUM_BRBE_RECORDS
  else
  (do
  if ((x == "SPE Events packet payload size") : Bool)
  then (pure 4)
  else
  (do
  if ((x == "SPE Data Source packet payload size") : Bool)
  then (pure 2)
  else
  (do
  if ((x == "Reserved Intermediate Physical Address size value") : Bool)
  then (pure 52)
  else
  (do
  if ((x == "Maximum Physical Address Size") : Bool)
  then readReg __supported_pa_size
  else
  (do
  if ((x == "Block BBM support level") : Bool)
  then readReg __block_bbm_implemented
  else
  (do
  if ((x == "SVE Extended BFloat16 instructions are implemented") : Bool)
  then readReg __has_sve_extended_bf16
  else
  (do
  if ((x == "Max implemented SVL") : Bool)
  then readReg __max_implemented_smeveclen
  else
  (do
  if ((x == "Data Cache Invalidate Watchpoint Size") : Bool)
  then (pure (4 *i (2 ^i (BitVec.toNat (_get_CTR_EL0_Type_DminLine (← readReg CTR_EL0))))))
  else
  (do
  if ((x == "Instruction Cache Invalidate by VA Size") : Bool)
  then (pure (4 *i (2 ^i (BitVec.toNat (_get_CTR_EL0_Type_DminLine (← readReg CTR_EL0))))))
  else
  (do
  if ((x == "Linesize for DC SW instructions") : Bool)
  then (pure (4 *i (2 ^i (BitVec.toNat (_get_CTR_EL0_Type_DminLine (← readReg CTR_EL0))))))
  else
  (do
  if ((x == "Associativity for DC SW instructions") : Bool)
  then (pure 2)
  else
  (do
  if ((x == "Numsets for DC SW instructions") : Bool)
  then (pure 2)
  else
    (do
      let _ : Unit := (print_endline (String.append x " is an unrecognized Implementation defined bit."))
      sail_assert false "src/impdefs.sail:746.20-746.21"
      throw Error.Exit)))))))))))))))))))

def __IMPDEF_integer (x : String) : SailM Int := do
  (ImpDefInt x)

def GetNumEventCounters (_ : Unit) : SailM Int := do
  (__IMPDEF_integer "Number of event counters")

def SecureOnlyImplementation (_ : Unit) : SailM Bool := do
  (__IMPDEF_boolean "Secure-only implementation")

def IsSecureEL2Enabled (_ : Unit) : SailM Bool := do
  if ((←((pure (HaveEL EL2)) <&&> (do
       (HaveSecureEL2Ext ())))) : Bool)
  then
    (do
      if ((HaveEL EL3) : Bool)
      then
        (do
          if ((←((pure (! (← (ELUsingAArch32 EL3)))) <&&> (do
               (pure ((_get_SCR_EL3_Type_EEL2 (← readReg SCR_EL3)) == 1#1))))) : Bool)
          then (pure true)
          else (pure false))
      else (SecureOnlyImplementation ()))
  else (pure false)

def EL2Enabled (_ : Unit) : SailM Bool := do
  ((pure (HaveEL EL2)) <&&> (do
    (((pure (! (HaveEL EL3))) <||> (do
      (pure ((_get_SCRType_NS (← (SCR_GEN_read ()))) == 1#1)))) <||> (do
      (IsSecureEL2Enabled ())))))

def undefined_HDCR_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def _get_HDCR_Type_HCCD (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 23 23)

def _get_MDCR_EL2_Type_HCCD (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 23 23)

def _get_HDCR_Type_HPMD (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 17 17)

def _get_MDCR_EL2_Type_HPMD (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 17 17)

def _get_HDCR_Type_HPME (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _get_MDCR_EL2_Type_HPME (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _get_HDCR_Type_HPMFZO (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 29 29)

def _get_MDCR_EL2_Type_HPMFZO (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 29 29)

def _get_HDCR_Type_HPMN (v : (BitVec 32)) : (BitVec 5) :=
  (Sail.BitVec.extractLsb v 4 0)

def _get_MDCR_EL2_Type_HPMN (v : (BitVec 64)) : (BitVec 5) :=
  (Sail.BitVec.extractLsb v 4 0)

def undefined_MDCR_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_MDCR_EL2_Type_E2PB (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 13 12)

def HDCR_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _HDCR ) : SailM HDCR_Type )
  (pure (Sail.BitVec.updateSubrange r 31 0 (BitVec.slice (← readReg MDCR_EL2) 0 32)))

def HaveFeatHPMN0 (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_HPMN0)

def HavePMUv3ICNTR (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_PMUv3_ICNTR)

def HaveAArch32 (_ : Unit) : Bool :=
  true

def UsingAArch32 (_ : Unit) : SailM Bool := do
  let aarch32 ← (( do (pure ((← readReg PSTATE).nRW == 1#1)) ) : SailM Bool )
  let _ ← (( do
    if ((! (HaveAArch32 ())) : Bool)
    then sail_assert (! aarch32) "src/v8_base.sail:4029.32-4029.33"
    else (pure ()) ) : SailM Unit )
  let _ ← (( do
    if ((! (← (HaveAArch64 ()))) : Bool)
    then sail_assert aarch32 "src/v8_base.sail:4032.22-4032.23"
    else (pure ()) ) : SailM Unit )
  (pure aarch32)

def HavePMUv3 (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_PMUv3)

def HaveRME (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_RME)

def HaveSecureState (_ : Unit) : SailM Bool := do
  if ((! (HaveEL EL3)) : Bool)
  then (SecureOnlyImplementation ())
  else
  (do
  if ((←((HaveRME ()) <&&> (do
       (pure (! (← (HaveSecureEL2Ext ()))))))) : Bool)
  then (pure false)
  else (pure true))

def EffectiveSCR_EL3_NS (_ : Unit) : SailM (BitVec 1) := do
  if ((! (← (HaveSecureState ()))) : Bool)
  then (pure 1#1)
  else
  (do
  if ((! (HaveEL EL3)) : Bool)
  then (pure 0#1)
  else (pure (_get_SCR_EL3_Type_NS (← readReg SCR_EL3))))

def Unreachable (_ : Unit) : SailM Unit := do
  sail_assert false "src/v8_base.sail:4096.16-4096.17"

def SecurityStateAtEL (EL : (BitVec 2)) : SailM SecurityState := SailME.run do
  let effective_nse_ns ← (( do (undefined_bitvector 2) ) : SailME SecurityState (BitVec 2) )
  let _ ← (( do
    if ((← (HaveRME ())) : Bool)
    then
      (do
        if ((EL == EL3) : Bool)
        then SailME.throw (SS_Root : SecurityState)
        else
          (do
            let effective_nse_ns ← (( do (pure ((_get_SCR_EL3_Type_NSE (← readReg SCR_EL3)) +++ (← (EffectiveSCR_EL3_NS ())))) ) : SailME SecurityState (BitVec 2) )
            match (effective_nse_ns : BitVec 2) with
            | 0b00 =>
              (do
                if ((← (HaveSecureEL2Ext ())) : Bool)
                then SailME.throw (SS_Secure : SecurityState)
                else (Unreachable ()))
            | 0b01 => SailME.throw (SS_NonSecure : SecurityState)
            | 0b11 => SailME.throw (SS_Realm : SecurityState)
            | _ => (Unreachable ())))
    else (pure ()) ) : SailME SecurityState Unit )
  if ((! (HaveEL EL3)) : Bool)
  then
    (do
      if ((← (SecureOnlyImplementation ())) : Bool)
      then (pure SS_Secure)
      else (pure SS_NonSecure))
  else
  (do
  if ((EL == EL3) : Bool)
  then (pure SS_Secure)
  else
    (do
      sail_assert (←((pure (EL != EL2)) <||> (do
        (EL2Enabled ())))) "src/v8_base.sail:4136.39-4136.40"
      if ((! (← (ELUsingAArch32 EL3))) : Bool)
      then
        (do
          if (((_get_SCR_EL3_Type_NS (← readReg SCR_EL3)) == 1#1) : Bool)
          then (pure SS_NonSecure)
          else (pure SS_Secure))
      else
      (do
      if (((_get_SCR_Type_NS (← readReg SCR)) == 1#1) : Bool)
      then (pure SS_NonSecure)
      else (pure SS_Secure))))

def CurrentSecurityState (_ : Unit) : SailM SecurityState := do
  (SecurityStateAtEL (← readReg PSTATE).EL)

def ExternalInvasiveDebugEnabled (_ : Unit) : SailM Bool := do
  (pure (BEq.beq (← readReg DBGEN) Signal_High))

def HaveNoninvasiveDebugAuth (_ : Unit) : SailM Bool := do
  (pure (! (← (IsFeatureImplemented FEAT_Debugv8p4))))

def ExternalNoninvasiveDebugEnabled (_ : Unit) : SailM Bool := do
  (((pure (! (← (HaveNoninvasiveDebugAuth ())))) <||> (do
    (ExternalInvasiveDebugEnabled ()))) <||> (do
    (pure (BEq.beq (← readReg NIDEN) Signal_High))))

def ExternalSecureInvasiveDebugEnabled (_ : Unit) : SailM Bool := do
  if ((←((pure (! (HaveEL EL3))) <&&> (do
       (pure (! (← (SecureOnlyImplementation ()))))))) : Bool)
  then (pure false)
  else ((ExternalInvasiveDebugEnabled ()) <&&> (do (pure (BEq.beq (← readReg SPIDEN) Signal_High))))

def ExternalSecureNoninvasiveDebugEnabled (_ : Unit) : SailM Bool := do
  if ((←((pure (! (HaveEL EL3))) <&&> (do
       (pure (! (← (SecureOnlyImplementation ()))))))) : Bool)
  then (pure false)
  else
  (do
  if ((← (HaveNoninvasiveDebugAuth ())) : Bool)
  then ((ExternalNoninvasiveDebugEnabled ()) <&&> (do ((pure (BEq.beq (← readReg SPIDEN) Signal_High)) <||> (do (pure (BEq.beq (← readReg SPNIDEN) Signal_High))))))
  else (ExternalSecureInvasiveDebugEnabled ()))

def undefined_EDSCR_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def _update_EDSCR_Type_EL (v : (BitVec 32)) (x : (BitVec 2)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 9 8 x)

def _update_EDSCR_Type_ERR (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 6 6 x)

def _update_EDSCR_Type_ITE (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 24 24 x)

def _update_EDSCR_Type_ITO (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 28 28 x)

def _update_EDSCR_Type_MA (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 20 20 x)

def _update_EDSCR_Type_NS (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 18 18 x)

def _update_EDSCR_Type_RW (v : (BitVec 32)) (x : (BitVec 4)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 13 10 x)

def _get_EDSCR_Type_SDD (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 16 16)

def _update_EDSCR_Type_SDD (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 16 16 x)

def _get_EDSCR_Type_STATUS (v : (BitVec 32)) : (BitVec 6) :=
  (Sail.BitVec.extractLsb v 5 0)

def _update_EDSCR_Type_STATUS (v : (BitVec 32)) (x : (BitVec 6)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 5 0 x)

def undefined_MDCCSR_EL0_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def EDSCR_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _EDSCR ) : SailM EDSCR_Type )
  (pure (Sail.BitVec.updateSubrange r 30 29 (BitVec.slice (← readReg MDCCSR_EL0) 29 2)))

def Halted (_ : Unit) : SailM Bool := do
  (pure (! (←((pure ((_get_EDSCR_Type_STATUS (← (EDSCR_read ()))) == 0b000001#6)) <||> (do (pure ((_get_EDSCR_Type_STATUS (← (EDSCR_read ()))) == 0b000010#6)))))))

def HaveHPMDExt (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_PMUv3p1)

def HaveNoSecurePMUDisableOverride (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_Debugv8p2)

def HavePMUv3p5 (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_PMUv3p5)

def HavePMUv3p7 (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_PMUv3p7)

def undefined_PMCNTENCLR_EL0_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_PMCNTENCLR_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def PMCNTENCLR_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _PMCNTENCLR ) : SailM PMCNTENCLR_Type )
  (pure (Sail.BitVec.updateSubrange r 31 0 (BitVec.slice (← readReg PMCNTENCLR_EL0) 0 32)))

def undefined_PMCR_EL0_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_PMCR_EL0_Type_DP (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)

def _get_PMCR_Type_DP (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)

def _get_PMCR_EL0_Type_E (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _get_PMBLIMITR_EL1_Type_E (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _get_PMCR_Type_E (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _get_PMCR_EL0_Type_FZO (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)

def _get_PMCR_Type_FZO (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)

def undefined_PMCR_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def PMCR_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _PMCR ) : SailM PMCR_Type )
  (pure (Sail.BitVec.updateSubrange r 31 0 (BitVec.slice (← readReg PMCR_EL0) 0 32)))

def undefined_PMINTENCLR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_PMINTENCLR_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def PMINTENCLR_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _PMINTENCLR ) : SailM PMINTENCLR_Type )
  (pure (Sail.BitVec.updateSubrange r 31 0 (BitVec.slice (← readReg PMINTENCLR_EL1) 0 32)))

def undefined_PMOVSCLR_EL0_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_PMOVSR_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def PMOVSR_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _PMOVSR ) : SailM PMOVSR_Type )
  (pure (Sail.BitVec.updateSubrange r 31 0 (BitVec.slice (← readReg PMOVSCLR_EL0) 0 32)))

def ConstrainUnpredictableBool (which : Unpredictable) : SailM Bool := do
  (__UNKNOWN_boolean ())

/-- Type quantifiers: n : Int -/
def PMUCounterIsHyp (n : Int) : SailM Bool := do
  if ((n == INSTRUCTION_COUNTER_ID) : Bool)
  then (pure false)
  else
  (do
  if ((n == CYCLE_COUNTER_ID) : Bool)
  then (pure false)
  else
    (do
      let resvd_for_el2 ← (( do (undefined_bool ()) ) : SailM Bool )
      if ((HaveEL EL2) : Bool)
      then
        (do
          let hpmn_bits ← (( do
            if ((← (HaveAArch64 ())) : Bool)
            then (pure (_get_MDCR_EL2_Type_HPMN (← readReg MDCR_EL2)))
            else (pure (_get_HDCR_Type_HPMN (← (HDCR_read ())))) ) : SailM (BitVec 5) )
          let resvd_for_el2 : Bool := (n ≥b (BitVec.toNat hpmn_bits))
          if ((←((pure ((BitVec.toNat hpmn_bits) >b (← (GetNumEventCounters ())))) <||> (do
               (pure ((! (← (HaveFeatHPMN0 ()))) && (IsZero hpmn_bits)))))) : Bool)
          then (do (ConstrainUnpredictableBool Unpredictable_CounterReservedForEL2))
          else (pure resvd_for_el2))
      else (pure false)))

/-- Type quantifiers: k_check_cnten : Bool, k_check_e : Bool, k_check_inten : Bool, k_exclude_cyc : Bool, k_exclude_sync : Bool, k_include_hi_name : Bool, k_include_lo_name : Bool -/
def PMUOverflowCondition (check_e : Bool) (check_cnten : Bool) (check_inten : Bool) (include_hi_name : Bool) (include_lo_name : Bool) (exclude_cyc : Bool) (exclude_sync : Bool) : SailM Bool := do
  let counters ← do (GetNumEventCounters ())
  let ovsf ← (( do (undefined_bitvector 64) ) : SailM (BitVec 64) )
  let ovsf ← (( do
    if ((← (HaveAArch64 ())) : Bool)
    then
      (do
        let ovsf ← do readReg PMOVSCLR_EL0
        let ovsf : (BitVec 64) := (Sail.BitVec.updateSubrange ovsf 63 33 (Zeros (n := 31)))
        if ((! (← (HavePMUv3ICNTR ()))) : Bool)
        then (pure (BitVec.update ovsf INSTRUCTION_COUNTER_ID (Bit 0#1)))
        else (pure ovsf))
    else (do (pure (Sail.BitVec.zeroExtend (← (PMOVSR_read ())) 64))) ) : SailM (BitVec 64) )
  let ovsf ← (( do
    if ((counters <b 31) : Bool)
    then
      (do
        sail_assert ((0 ≤b counters) && (counters ≤b 30)) "src/v8_base.sail:4603.61-4603.62"
        (pure (Sail.BitVec.updateSubrange ovsf 30 counters (Zeros (n := (31 -i counters))))))
    else (pure ovsf) ) : SailM (BitVec 64) )
  let ovsf ← (( do
    let loop_idx_lower := 0
    let loop_idx_upper := (counters -i 1)
    let mut loop_vars := ovsf
    for idx in [loop_idx_lower:loop_idx_upper:1]i do
      let ovsf := loop_vars
      loop_vars ← do
        let E ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
        let is_hyp ← (( do (PMUCounterIsHyp idx) ) : SailM Bool )
        let E ← (( do
          if ((← (HaveAArch64 ())) : Bool)
          then
            (do
              if (is_hyp : Bool)
              then (pure (_get_MDCR_EL2_Type_HPME (← readReg MDCR_EL2)))
              else (pure (_get_PMCR_EL0_Type_E (← readReg PMCR_EL0))))
          else
            (do
              if (is_hyp : Bool)
              then (pure (_get_HDCR_Type_HPME (← (HDCR_read ()))))
              else (pure (_get_PMCR_Type_E (← (PMCR_read ()))))) ) : SailM (BitVec 1) )
        let ovsf ← (( do
          if (check_e : Bool)
          then
            (do
              sail_assert ((0 ≤b idx) && (idx <b 64)) "src/v8_base.sail:4615.64-4615.65"
              (pure (BitVec.update ovsf idx (Bit ((BitVec.join1 [(BitVec.access ovsf idx)]) &&& E)))))
          else (pure ovsf) ) : SailM (BitVec 64) )
        if ((((! is_hyp) && (! include_lo_name)) || (is_hyp && (! include_hi_name))) : Bool)
        then
          (do
            sail_assert ((0 ≤b idx) && (idx <b 64)) "src/v8_base.sail:4619.64-4619.65"
            (pure (BitVec.update ovsf idx (Bit 0#1))))
        else (pure ovsf)
    (pure loop_vars) ) : SailM (BitVec 64) )
  let ovsf : (BitVec 64) :=
    if ((exclude_cyc || (! include_lo_name)) : Bool)
    then (BitVec.update ovsf CYCLE_COUNTER_ID (Bit 0#1))
    else ovsf
  let ovsf ← (( do
    if (check_e : Bool)
    then (do (pure (BitVec.update ovsf CYCLE_COUNTER_ID (Bit ((BitVec.join1 [(BitVec.access ovsf CYCLE_COUNTER_ID)]) &&& (_get_PMCR_EL0_Type_E (← readReg PMCR_EL0)))))))
    else (pure ovsf) ) : SailM (BitVec 64) )
  let ovsf ← (( do
    if ((←((HaveAArch64 ()) <&&> (do
         (HavePMUv3ICNTR ())))) : Bool)
    then
      (do
        let ovsf : (BitVec 64) :=
          if ((! include_lo_name) : Bool)
          then (BitVec.update ovsf INSTRUCTION_COUNTER_ID (Bit 0#1))
          else ovsf
        if (check_e : Bool)
        then (do (pure (BitVec.update ovsf INSTRUCTION_COUNTER_ID (Bit ((BitVec.join1 [(BitVec.access ovsf INSTRUCTION_COUNTER_ID)]) &&& (_get_PMCR_EL0_Type_E (← readReg PMCR_EL0)))))))
        else (pure ovsf))
    else (pure ovsf) ) : SailM (BitVec 64) )
  let ovsf ← (( do
    if (check_cnten : Bool)
    then
      (do
        let cnten ← (( do
          if ((← (HaveAArch64 ())) : Bool)
          then readReg PMCNTENCLR_EL0
          else (pure (Sail.BitVec.zeroExtend (← (PMCNTENCLR_read ())) 64)) ) : SailM (BitVec 64) )
        (pure (ovsf &&& cnten)))
    else (pure ovsf) ) : SailM (BitVec 64) )
  let ovsf ← (( do
    if (check_inten : Bool)
    then
      (do
        let inten ← (( do
          if ((← (HaveAArch64 ())) : Bool)
          then readReg PMINTENCLR_EL1
          else (pure (Sail.BitVec.zeroExtend (← (PMINTENCLR_read ())) 64)) ) : SailM (BitVec 64) )
        (pure (ovsf &&& inten)))
    else (pure ovsf) ) : SailM (BitVec 64) )
  (pure (! (IsZero ovsf)))

/-- Type quantifiers: k_resvd_for_el2 : Bool -/
def HiLoPMUOverflow (resvd_for_el2 : Bool) : SailM Bool := do
  let check_cnten : Bool := false
  let check_e : Bool := false
  let check_inten : Bool := false
  let include_lo_name : Bool := (! resvd_for_el2)
  let include_hi_name : Bool := resvd_for_el2
  let exclude_cyc : Bool := false
  let exclude_sync : Bool := false
  (PMUOverflowCondition check_e check_cnten check_inten include_hi_name include_lo_name exclude_cyc exclude_sync)

def undefined_MDCR_EL3_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_MDCR_EL3_Type_E3BREC (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 38 38)

def _get_MDCR_EL3_Type_E3BREW (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 37 37)

def _get_MDCR_EL3_Type_MCCD (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 34 34)

def _get_MDCR_EL3_Type_MPMX (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 35 35)

def _get_MDCR_EL3_Type_NSPB (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 13 12)

def _get_MDCR_EL3_Type_NSPBE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 11 11)

def _get_MDCR_EL3_Type_SBRBE (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 33 32)

def _get_MDCR_EL3_Type_SCCD (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 23 23)

def _get_SDCR_Type_SCCD (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 23 23)

def _get_MDCR_EL3_Type_SPME (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 17 17)

def _get_SDCR_Type_SPME (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 17 17)

def undefined_PMCCFILTR_EL0_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_PMCCFILTR_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def PMCCFILTR_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _PMCCFILTR ) : SailM PMCCFILTR_Type )
  (pure (Sail.BitVec.updateSubrange r 31 0 (BitVec.slice (← readReg PMCCFILTR_EL0) 0 32)))

def undefined_PMCNTENSET_EL0_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_PMCNTENSET_EL0_Type_C (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 31 31)

def _get_PMCNTENSET_Type_C (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 31 31)

def _get_PMCNTENSET_EL0_Type_F0 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 32 32)

def undefined_PMCNTENSET_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def PMCNTENSET_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _PMCNTENSET ) : SailM PMCNTENSET_Type )
  (pure (Sail.BitVec.updateSubrange r 31 0 (BitVec.slice (← readReg PMCNTENSET_EL0) 0 32)))

def undefined_PMEVTYPER_EL0_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_PMEVTYPER_EL0_Type_evtCount (v : (BitVec 64)) : (BitVec 16) :=
  ((Sail.BitVec.extractLsb v 15 10) +++ (Sail.BitVec.extractLsb v 9 0))

def _get_PMEVTYPER_Type_evtCount (v : (BitVec 32)) : (BitVec 16) :=
  ((Sail.BitVec.extractLsb v 15 10) +++ (Sail.BitVec.extractLsb v 9 0))

def undefined_PMEVTYPER_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

/-- Type quantifiers: n : Nat, 0 ≤ n ∧ n < 31 -/
def PMEVTYPER_read (n : Nat) : SailM (BitVec 32) := do
  let r ← (( do (pure (GetElem?.getElem! (← readReg _PMEVTYPER) n)) ) : SailM PMEVTYPER_Type )
  (pure (Sail.BitVec.updateSubrange r 31 0 (BitVec.slice (GetElem?.getElem! (← readReg PMEVTYPER_EL0) n) 0 32)))

def undefined_PMICFILTR_EL0_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_SDCR_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def undefined_SDER32_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_SDER32_EL3_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_SDER32_EL3_Type_SUNIDEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _get_SDER_Type_SUNIDEN (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def SDER32_EL3_read (_ : Unit) : SailM (BitVec 64) := do
  let r ← (( do readReg _SDER32_EL3 ) : SailM SDER32_EL3_Type )
  (pure (Sail.BitVec.updateSubrange r 63 0 (BitVec.slice (← readReg SDER32_EL2) 0 64)))

def undefined_SDER_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def SDER_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _SDER ) : SailM SDER_Type )
  if ((HaveEL EL3) : Bool)
  then (do (pure (Sail.BitVec.updateSubrange r 31 0 (BitVec.slice (← (SDER32_EL3_read ())) 0 32))))
  else (do (pure (Sail.BitVec.updateSubrange r 31 0 (BitVec.slice (← readReg SDER32_EL2) 0 32))))

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ 32 -/
def CountPMUEvents (idx : Nat) : SailM Bool := do
  let dp ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
  let hccd ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
  let hpmd ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
  let sccd ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
  let num_counters ← do (GetNumEventCounters ())
  sail_assert (←((pure ((idx == CYCLE_COUNTER_ID) || (idx <b num_counters))) <||> (do
    ((pure (idx == INSTRUCTION_COUNTER_ID)) <&&> (do
      (HavePMUv3ICNTR ())))))) "src/v8_base.sail:4945.108-4945.109"
  let enabled ← (( do (undefined_bool ()) ) : SailM Bool )
  let filtered ← (( do (undefined_bool ()) ) : SailM Bool )
  let E ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
  let debug ← (( do (Halted ()) ) : SailM Bool )
  let resvd_for_el2 ← (( do (PMUCounterIsHyp idx) ) : SailM Bool )
  let ss ← (( do (CurrentSecurityState ()) ) : SailM SecurityState )
  let enabled ← (( do
    let questionMark := idx
    if ((questionMark == INSTRUCTION_COUNTER_ID) : Bool)
    then
      (do
        sail_assert (← (HaveAArch64 ())) "src/v8_base.sail:4954.30-4954.31"
        ((pure ((_get_PMCR_EL0_Type_E (← readReg PMCR_EL0)) == 1#1)) <&&> (do
          (pure ((_get_PMCNTENSET_EL0_Type_F0 (← readReg PMCNTENSET_EL0)) == 1#1)))))
    else
    (do
    if ((questionMark == CYCLE_COUNTER_ID) : Bool)
    then
      (do
        if ((← (HaveAArch64 ())) : Bool)
        then (do ((pure ((_get_PMCR_EL0_Type_E (← readReg PMCR_EL0)) == 1#1)) <&&> (do (pure ((_get_PMCNTENSET_EL0_Type_C (← readReg PMCNTENSET_EL0)) == 1#1)))))
        else (do ((pure ((_get_PMCR_Type_E (← (PMCR_read ()))) == 1#1)) <&&> (do (pure ((_get_PMCNTENSET_Type_C (← (PMCNTENSET_read ()))) == 1#1))))))
    else
      (do
        let E ← (( do
          if (resvd_for_el2 : Bool)
          then
            (do
              if ((← (HaveAArch64 ())) : Bool)
              then (pure (_get_MDCR_EL2_Type_HPME (← readReg MDCR_EL2)))
              else (pure (_get_HDCR_Type_HPME (← (HDCR_read ())))))
          else
            (do
              if ((← (HaveAArch64 ())) : Bool)
              then (pure (_get_PMCR_EL0_Type_E (← readReg PMCR_EL0)))
              else (pure (_get_PMCR_Type_E (← (PMCR_read ()))))) ) : SailM (BitVec 1) )
        if ((← (HaveAArch64 ())) : Bool)
        then (do ((pure (E == 1#1)) <&&> (do (pure ((BitVec.join1 [(BitVec.access (← readReg PMCNTENSET_EL0) idx)]) == 1#1)))))
        else
          (do
            sail_assert ((0 ≤b idx) && (idx <b 32)) "src/v8_base.sail:4973.56-4973.57"
            ((pure (E == 1#1)) <&&> (do
              (pure ((BitVec.join1 [(BitVec.access (← (PMCNTENSET_read ())) idx)]) == 1#1))))))) ) : SailM Bool )
  let prohibited : Bool := false
  let prohibited ← (( do
    if (((HaveEL EL3) && (BEq.beq ss SS_Secure)) : Bool)
    then
      (do
        let prohibited ← (( do
          if ((! (← (ELUsingAArch32 EL3))) : Bool)
          then (do (((pure ((_get_MDCR_EL3_Type_SPME (← readReg MDCR_EL3)) == 0#1)) <&&> (do (HavePMUv3p7 ()))) <&&> (do (pure ((_get_MDCR_EL3_Type_MPMX (← readReg MDCR_EL3)) == 0#1)))))
          else (do (pure ((_get_SDCR_Type_SPME (← readReg SDCR)) == 0#1))) ) : SailM Bool )
        if ((←((pure prohibited) <&&> (do
             (pure ((← readReg PSTATE).EL == EL0))))) : Bool)
        then
          (do
            if ((← (ELUsingAArch32 EL3)) : Bool)
            then (do (pure ((_get_SDER_Type_SUNIDEN (← (SDER_read ()))) == 0#1)))
            else
            (do
            if ((← (ELUsingAArch32 EL1)) : Bool)
            then (do (pure ((_get_SDER32_EL3_Type_SUNIDEN (← (SDER32_EL3_read ()))) == 0#1)))
            else (pure prohibited)))
        else (pure prohibited))
    else (pure prohibited) ) : SailM Bool )
  let prohibited ← (( do
    if ((←((((pure (! prohibited)) <&&> (do
         (HavePMUv3p7 ()))) <&&> (do
         (pure ((← readReg PSTATE).EL == EL3)))) <&&> (do
         (HaveAArch64 ())))) : Bool)
    then (do ((pure ((_get_MDCR_EL3_Type_MPMX (← readReg MDCR_EL3)) == 1#1)) <&&> (do (pure (((_get_MDCR_EL3_Type_SPME (← readReg MDCR_EL3)) == 0#1) || (! resvd_for_el2))))))
    else (pure prohibited) ) : SailM Bool )
  let prohibited ← (( do
    if (((←(((pure (! prohibited)) <&&> (do
           (pure ((← readReg PSTATE).EL == EL2)))) <&&> (do
           (HaveHPMDExt ())))) && (! resvd_for_el2)) : Bool)
    then
      (do
        let hpmd ← (( do
          if ((← (HaveAArch64 ())) : Bool)
          then (pure (_get_MDCR_EL2_Type_HPMD (← readReg MDCR_EL2)))
          else (pure (_get_HDCR_Type_HPMD (← (HDCR_read ())))) ) : SailM (BitVec 1) )
        (pure (hpmd == 1#1)))
    else (pure prohibited) ) : SailM Bool )
  let prohibited ← (( do
    if ((←((pure prohibited) <&&> (do
         (pure (! (← (HaveNoSecurePMUDisableOverride ()))))))) : Bool)
    then (do (pure (! (← (ExternalSecureNoninvasiveDebugEnabled ())))))
    else (pure prohibited) ) : SailM Bool )
  let frozen : Bool := false
  let frozen ← (( do
    if ((← (HavePMUv3p7 ())) : Bool)
    then
      (do
        let FZ ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
        let FZ ← (( do
          if (resvd_for_el2 : Bool)
          then
            (do
              if ((← (HaveAArch64 ())) : Bool)
              then (pure (_get_MDCR_EL2_Type_HPMFZO (← readReg MDCR_EL2)))
              else (pure (_get_HDCR_Type_HPMFZO (← (HDCR_read ())))))
          else
            (do
              if ((← (HaveAArch64 ())) : Bool)
              then (pure (_get_PMCR_EL0_Type_FZO (← readReg PMCR_EL0)))
              else (pure (_get_PMCR_Type_FZO (← (PMCR_read ()))))) ) : SailM (BitVec 1) )
        ((pure (FZ == 1#1)) <&&> (do
          (HiLoPMUOverflow resvd_for_el2))))
    else (pure frozen) ) : SailM Bool )
  let (enabled, frozen, prohibited) ← (( do
    if (((prohibited || frozen) && (idx == CYCLE_COUNTER_ID)) : Bool)
    then
      (do
        let dp ← (( do
          if ((← (HaveAArch64 ())) : Bool)
          then (pure (_get_PMCR_EL0_Type_DP (← readReg PMCR_EL0)))
          else (pure (_get_PMCR_Type_DP (← (PMCR_read ())))) ) : SailM (BitVec 1) )
        let enabled : Bool := (enabled && (dp == 0#1))
        let prohibited : Bool := false
        let frozen : Bool := false
        (pure (enabled, frozen, prohibited)))
    else (pure (enabled, frozen, prohibited)) ) : SailM (Bool × Bool × Bool) )
  let prohibited ← (( do
    if (((← (HavePMUv3p5 ())) && (idx == CYCLE_COUNTER_ID)) : Bool)
    then
      (do
        let prohibited ← (( do
          if (((HaveEL EL3) && (BEq.beq ss SS_Secure)) : Bool)
          then
            (do
              let sccd ← (( do
                if ((← (HaveAArch64 ())) : Bool)
                then (pure (_get_MDCR_EL3_Type_SCCD (← readReg MDCR_EL3)))
                else (pure (_get_SDCR_Type_SCCD (← readReg SDCR))) ) : SailM (BitVec 1) )
              if ((sccd == 1#1) : Bool)
              then (pure true)
              else (pure prohibited))
          else (pure prohibited) ) : SailM Bool )
        if (((← readReg PSTATE).EL == EL2) : Bool)
        then
          (do
            let hccd ← (( do
              if ((← (HaveAArch64 ())) : Bool)
              then (pure (_get_MDCR_EL2_Type_HCCD (← readReg MDCR_EL2)))
              else (pure (_get_HDCR_Type_HCCD (← (HDCR_read ())))) ) : SailM (BitVec 1) )
            if ((hccd == 1#1) : Bool)
            then (pure true)
            else (pure prohibited))
        else (pure prohibited))
    else (pure prohibited) ) : SailM Bool )
  let prohibited ← (( do
    if (((← (HavePMUv3p7 ())) && (idx == CYCLE_COUNTER_ID)) : Bool)
    then
      (do
        if ((←(((pure ((← readReg PSTATE).EL == EL3)) <&&> (do
             (HaveAArch64 ()))) <&&> (do
             (pure ((_get_MDCR_EL3_Type_MCCD (← readReg MDCR_EL3)) == 1#1))))) : Bool)
        then (pure true)
        else (pure prohibited))
    else (pure prohibited) ) : SailM Bool )
  let filter ← (( do (undefined_bitvector 32) ) : SailM (BitVec 32) )
  let filter ← (( do
    let questionMark := idx
    if ((questionMark == INSTRUCTION_COUNTER_ID) : Bool)
    then (do (pure (Sail.BitVec.extractLsb (← readReg PMICFILTR_EL0) 31 0)))
    else
    (do
    if ((questionMark == CYCLE_COUNTER_ID) : Bool)
    then
      (do
        if ((← (HaveAArch64 ())) : Bool)
        then (pure (Sail.BitVec.extractLsb (← readReg PMCCFILTR_EL0) 31 0))
        else (PMCCFILTR_read ()))
    else
      (do
        if ((← (HaveAArch64 ())) : Bool)
        then
          (do
            sail_assert ((0 ≤b idx) && (idx <b 32)) "src/v8_base.sail:5058.56-5058.57"
            (pure (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg PMEVTYPER_EL0) idx) 31 0)))
        else
          (do
            sail_assert ((0 ≤b idx) && (idx <b 31)) "src/v8_base.sail:5061.56-5061.57"
            (PMEVTYPER_read idx)))) ) : SailM (BitVec 32) )
  let filter := filter
  let P : (BitVec 1) := (BitVec.join1 [(BitVec.access filter 31)])
  let U : (BitVec 1) := (BitVec.join1 [(BitVec.access filter 30)])
  let NSK : (BitVec 1) :=
    if ((HaveEL EL3) : Bool)
    then (BitVec.join1 [(BitVec.access filter 29)])
    else 0#1
  let NSU : (BitVec 1) :=
    if ((HaveEL EL3) : Bool)
    then (BitVec.join1 [(BitVec.access filter 28)])
    else 0#1
  let NSH : (BitVec 1) :=
    if ((HaveEL EL2) : Bool)
    then (BitVec.join1 [(BitVec.access filter 27)])
    else 0#1
  let M ← (( do
    if ((←((pure (HaveEL EL3)) <&&> (do
         (HaveAArch64 ())))) : Bool)
    then (pure (BitVec.join1 [(BitVec.access filter 26)]))
    else (pure 0#1) ) : SailM (BitVec 1) )
  let SH ← (( do
    if ((←((pure (HaveEL EL3)) <&&> (do
         (HaveSecureEL2Ext ())))) : Bool)
    then (pure (BitVec.join1 [(BitVec.access filter 24)]))
    else (pure 0#1) ) : SailM (BitVec 1) )
  let RLK ← (( do
    if ((← (HaveRME ())) : Bool)
    then (pure (BitVec.join1 [(BitVec.access filter 22)]))
    else (pure 0#1) ) : SailM (BitVec 1) )
  let RLU ← (( do
    if ((← (HaveRME ())) : Bool)
    then (pure (BitVec.join1 [(BitVec.access filter 21)]))
    else (pure 0#1) ) : SailM (BitVec 1) )
  let RLH ← (( do
    if ((← (HaveRME ())) : Bool)
    then (pure (BitVec.join1 [(BitVec.access filter 20)]))
    else (pure 0#1) ) : SailM (BitVec 1) )
  let ss ← (( do (CurrentSecurityState ()) ) : SailM SecurityState )
  let filtered ← (( do
    let questionMark ← do (pure (← readReg PSTATE).EL)
    if ((questionMark == EL0) : Bool)
    then
      (match ss with
      | .SS_NonSecure => (pure (U != NSU))
      | .SS_Secure => (pure (U == 1#1))
      | .SS_Realm => (pure (U != RLU))
      | _ => (pure filtered))
    else
    (do
    if ((questionMark == EL1) : Bool)
    then
      (match ss with
      | .SS_NonSecure => (pure (P != NSK))
      | .SS_Secure => (pure (P == 1#1))
      | .SS_Realm => (pure (P != RLK))
      | _ => (pure filtered))
    else
    (do
    if ((questionMark == EL2) : Bool)
    then
      (match ss with
      | .SS_NonSecure => (pure (NSH == 0#1))
      | .SS_Secure => (pure (NSH == SH))
      | .SS_Realm => (pure (NSH == RLH))
      | _ => (pure filtered))
    else
    (do
    if ((questionMark == EL3) : Bool)
    then
      (do
        if ((← (HaveAArch64 ())) : Bool)
        then (pure (M != P))
        else (pure (P == 1#1)))
    else (pure filtered)))) ) : SailM Bool )
  (pure (((((! debug) && enabled) && (! prohibited)) && (! filtered)) && (! frozen)))

def undefined_PMICNTR_EL0_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_PMICNTR_EL0_Type (v : (BitVec 64)) : (BitVec 64) :=
  v

def undefined_PMOVSSET_EL0_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

/-- Type quantifiers: increment_name : Int -/
def IncrementInstructionCounter (increment_name : Int) : SailM Unit := do
  if ((← (CountPMUEvents INSTRUCTION_COUNTER_ID)) : Bool)
  then
    (do
      let old_value ← do (pure (BitVec.toNat (← readReg PMICNTR_EL0)))
      let new_value := (old_value +i increment_name)
      writeReg PMICNTR_EL0 (Mk_PMICNTR_EL0_Type (integer_subrange new_value 63 0))
      if (((BitVec.join1 [(integer_access old_value 64)]) != (BitVec.join1 [(integer_access new_value 64)])) : Bool)
      then
        (do
          writeReg PMOVSSET_EL0 (Sail.BitVec.updateSubrange (← readReg PMOVSSET_EL0) 32 32 1#1)
          writeReg PMOVSCLR_EL0 (Sail.BitVec.updateSubrange (← readReg PMOVSCLR_EL0) 32 32 1#1))
      else (pure ()))
  else (pure ())

def HaveStatisticalProfilingv1p1 (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_SPEv1p1)

def HaveStatisticalProfilingv1p4 (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_SPEv1p4)

def SPEEvent (pmuevent : (BitVec 16)) : SailM Unit := SailME.run do
  let questionMark := pmuevent
  if ((questionMark == PMU_EVENT_DSNP_HIT_RD) : Bool)
  then
    (do
      if ((← (HaveStatisticalProfilingv1p4 ())) : Bool)
      then writeReg SPESampleEvents (BitVec.update (← readReg SPESampleEvents) 23 (Bit 1#1))
      else (pure ()))
  else
  (do
  if ((questionMark == PMU_EVENT_L1D_LFB_HIT_RD) : Bool)
  then
    (do
      if ((← (HaveStatisticalProfilingv1p4 ())) : Bool)
      then writeReg SPESampleEvents (BitVec.update (← readReg SPESampleEvents) 22 (Bit 1#1))
      else (pure ()))
  else
  (do
  if ((questionMark == PMU_EVENT_L2D_LFB_HIT_RD) : Bool)
  then
    (do
      if ((← (HaveStatisticalProfilingv1p4 ())) : Bool)
      then writeReg SPESampleEvents (BitVec.update (← readReg SPESampleEvents) 22 (Bit 1#1))
      else (pure ()))
  else
  (do
  if ((questionMark == PMU_EVENT_L3D_LFB_HIT_RD) : Bool)
  then
    (do
      if ((← (HaveStatisticalProfilingv1p4 ())) : Bool)
      then writeReg SPESampleEvents (BitVec.update (← readReg SPESampleEvents) 22 (Bit 1#1))
      else (pure ()))
  else
  (do
  if ((questionMark == PMU_EVENT_LL_LFB_HIT_RD) : Bool)
  then
    (do
      if ((← (HaveStatisticalProfilingv1p4 ())) : Bool)
      then writeReg SPESampleEvents (BitVec.update (← readReg SPESampleEvents) 22 (Bit 1#1))
      else (pure ()))
  else
  (do
  if ((questionMark == PMU_EVENT_L1D_CACHE_HITM_RD) : Bool)
  then
    (do
      if ((← (HaveStatisticalProfilingv1p4 ())) : Bool)
      then writeReg SPESampleEvents (BitVec.update (← readReg SPESampleEvents) 21 (Bit 1#1))
      else (pure ()))
  else
  (do
  if ((questionMark == PMU_EVENT_L2D_CACHE_HITM_RD) : Bool)
  then
    (do
      if ((← (HaveStatisticalProfilingv1p4 ())) : Bool)
      then writeReg SPESampleEvents (BitVec.update (← readReg SPESampleEvents) 21 (Bit 1#1))
      else (pure ()))
  else
  (do
  if ((questionMark == PMU_EVENT_L3D_CACHE_HITM_RD) : Bool)
  then
    (do
      if ((← (HaveStatisticalProfilingv1p4 ())) : Bool)
      then writeReg SPESampleEvents (BitVec.update (← readReg SPESampleEvents) 21 (Bit 1#1))
      else (pure ()))
  else
  (do
  if ((questionMark == PMU_EVENT_LL_CACHE_HITM_RD) : Bool)
  then
    (do
      if ((← (HaveStatisticalProfilingv1p4 ())) : Bool)
      then writeReg SPESampleEvents (BitVec.update (← readReg SPESampleEvents) 21 (Bit 1#1))
      else (pure ()))
  else
  (do
  if ((questionMark == PMU_EVENT_L2D_CACHE_LMISS_RD) : Bool)
  then
    (do
      if ((← (HaveStatisticalProfilingv1p4 ())) : Bool)
      then writeReg SPESampleEvents (BitVec.update (← readReg SPESampleEvents) 20 (Bit 1#1))
      else (pure ()))
  else
  (do
  if ((questionMark == PMU_EVENT_L2D_CACHE_RD) : Bool)
  then
    (do
      if ((← (HaveStatisticalProfilingv1p4 ())) : Bool)
      then writeReg SPESampleEvents (BitVec.update (← readReg SPESampleEvents) 19 (Bit 1#1))
      else (pure ()))
  else
  (do
  if ((questionMark == PMU_EVENT_SVE_PRED_EMPTY_SPEC) : Bool)
  then
    (do
      if ((← (HaveStatisticalProfilingv1p1 ())) : Bool)
      then writeReg SPESampleEvents (BitVec.update (← readReg SPESampleEvents) 18 (Bit 1#1))
      else (pure ()))
  else
  (do
  if ((questionMark == PMU_EVENT_SVE_PRED_PARTIAL_SPEC) : Bool)
  then
    (do
      if ((← (HaveStatisticalProfilingv1p1 ())) : Bool)
      then writeReg SPESampleEvents (BitVec.update (← readReg SPESampleEvents) 17 (Bit 1#1))
      else (pure ()))
  else
  (do
  if ((questionMark == PMU_EVENT_LDST_ALIGN_LAT) : Bool)
  then
    (do
      if ((← (HaveStatisticalProfilingv1p1 ())) : Bool)
      then writeReg SPESampleEvents (BitVec.update (← readReg SPESampleEvents) 11 (Bit 1#1))
      else (pure ()))
  else
  (do
  if ((questionMark == PMU_EVENT_REMOTE_ACCESS) : Bool)
  then writeReg SPESampleEvents (BitVec.update (← readReg SPESampleEvents) 10 (Bit 1#1))
  else
  (do
  if ((questionMark == PMU_EVENT_LL_CACHE_MISS) : Bool)
  then writeReg SPESampleEvents (BitVec.update (← readReg SPESampleEvents) 9 (Bit 1#1))
  else
  (do
  if ((questionMark == PMU_EVENT_LL_CACHE) : Bool)
  then writeReg SPESampleEvents (BitVec.update (← readReg SPESampleEvents) 8 (Bit 1#1))
  else
  (do
  if ((questionMark == PMU_EVENT_BR_MIS_PRED) : Bool)
  then writeReg SPESampleEvents (BitVec.update (← readReg SPESampleEvents) 7 (Bit 1#1))
  else
  (do
  if ((questionMark == PMU_EVENT_BR_MIS_PRED_RETIRED) : Bool)
  then writeReg SPESampleEvents (BitVec.update (← readReg SPESampleEvents) 7 (Bit 1#1))
  else
  (do
  if ((questionMark == PMU_EVENT_DTLB_WALK) : Bool)
  then writeReg SPESampleEvents (BitVec.update (← readReg SPESampleEvents) 5 (Bit 1#1))
  else
  (do
  if ((questionMark == PMU_EVENT_L1D_TLB) : Bool)
  then writeReg SPESampleEvents (BitVec.update (← readReg SPESampleEvents) 4 (Bit 1#1))
  else
  (do
  if ((questionMark == PMU_EVENT_L1D_CACHE_REFILL) : Bool)
  then
    (do
      if ((! (← (HaveStatisticalProfilingv1p4 ()))) : Bool)
      then writeReg SPESampleEvents (BitVec.update (← readReg SPESampleEvents) 3 (Bit 1#1))
      else (pure ()))
  else
  (do
  if ((questionMark == PMU_EVENT_L1D_CACHE_LMISS_RD) : Bool)
  then
    (do
      if ((← (HaveStatisticalProfilingv1p4 ())) : Bool)
      then writeReg SPESampleEvents (BitVec.update (← readReg SPESampleEvents) 3 (Bit 1#1))
      else (pure ()))
  else
  (do
  if ((questionMark == PMU_EVENT_L1D_CACHE) : Bool)
  then writeReg SPESampleEvents (BitVec.update (← readReg SPESampleEvents) 2 (Bit 1#1))
  else
  (do
  if ((questionMark == PMU_EVENT_INST_RETIRED) : Bool)
  then writeReg SPESampleEvents (BitVec.update (← readReg SPESampleEvents) 1 (Bit 1#1))
  else
  (do
  if ((questionMark == PMU_EVENT_EXC_TAKEN) : Bool)
  then writeReg SPESampleEvents (BitVec.update (← readReg SPESampleEvents) 0 (Bit 1#1))
  else SailME.throw (() : Unit))))))))))))))))))))))))))

/-- Type quantifiers: idx : Int, increment_name : Int -/
def PMUEvent__2 (pmuevent : (BitVec 16)) (increment_name : Int) (idx : Int) : SailM Unit := do
  if ((! (← (HavePMUv3 ()))) : Bool)
  then (pure ())
  else
  (do
  if ((← (UsingAArch32 ())) : Bool)
  then
    (do
      sail_assert ((0 ≤b idx) && (idx <b 31)) "src/v8_base.sail:5380.50-5380.51"
      if (((_get_PMEVTYPER_Type_evtCount (← (PMEVTYPER_read idx))) == pmuevent) : Bool)
      then writeReg PMUEventAccumulator (vectorUpdate (← readReg PMUEventAccumulator) idx ((GetElem?.getElem! (← readReg PMUEventAccumulator) idx) +i increment_name))
      else (pure ()))
  else
    (do
      sail_assert ((0 ≤b idx) && (idx <b 32)) "src/v8_base.sail:5386.50-5386.51"
      if (((_get_PMEVTYPER_EL0_Type_evtCount (GetElem?.getElem! (← readReg PMEVTYPER_EL0) idx)) == pmuevent) : Bool)
      then
        (do
          sail_assert ((0 ≤b idx) && (idx <b 31)) "src/v8_base.sail:5388.54-5388.55"
          writeReg PMUEventAccumulator (vectorUpdate (← readReg PMUEventAccumulator) idx ((GetElem?.getElem! (← readReg PMUEventAccumulator) idx) +i increment_name)))
      else (pure ())))

/-- Type quantifiers: increment_name : Int -/
def PMUEvent__1 (pmuevent : (BitVec 16)) (increment_name : Int) : SailM Unit := do
  let _ ← (( do
    if ((← readReg SPESampleInFlight) : Bool)
    then (SPEEvent pmuevent)
    else (pure ()) ) : SailM Unit )
  if ((←((pure ((_get_PMCR_EL0_Type_E (← readReg PMCR_EL0)) == 0#1)) <&&> (do
       (pure ((_get_MDCR_EL2_Type_HPME (← readReg MDCR_EL2)) == 0#1))))) : Bool)
  then (pure ())
  else
    (do
      let counters ← do (GetNumEventCounters ())
      let _ ← (( do
        if ((counters != 0) : Bool)
        then
          (do
            let loop_idx_lower := 0
            let loop_idx_upper := (counters -i 1)
            let mut loop_vars := ()
            for idx in [loop_idx_lower:loop_idx_upper:1]i do
              let () := loop_vars
              loop_vars ← do (PMUEvent__2 pmuevent increment_name idx)
            (pure loop_vars))
        else (pure ()) ) : SailM Unit )
      if (((←((HaveAArch64 ()) <&&> (do
             (HavePMUv3ICNTR ())))) && (pmuevent == PMU_EVENT_INST_RETIRED)) : Bool)
      then (IncrementInstructionCounter increment_name)
      else (pure ()))

def PMUEvent (pmuevent : (BitVec 16)) : SailM Unit := do
  (PMUEvent__1 pmuevent 1)

def undefined_BRBCR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_BRBCR_EL1_Type_CC (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _get_BRBCR_EL2_Type_CC (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _get_BRBCR_EL1_Type_E0BRE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _get_BRBCR_EL1_Type_E1BRE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _get_BRBCR_EL1_Type_EXCEPTION (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 23 23)

def _get_BRBCR_EL2_Type_EXCEPTION (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 23 23)

def _get_BRBCR_EL1_Type_MPRED (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)

def _get_BRBCR_EL2_Type_MPRED (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)

def undefined_BRBCR_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_BRBCR_EL2_Type_E0HBRE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _get_BRBCR_EL2_Type_E2BRE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def undefined_BRBFCR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_BRBFCR_EL1_Type_CONDDIR (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 22 22)

def _get_BRBFCR_EL1_Type_DIRCALL (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 21 21)

def _get_BRBFCR_EL1_Type_DIRECT (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 17 17)

def _get_BRBFCR_EL1_Type_EnI (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 16 16)

def _get_BRBFCR_EL1_Type_INDCALL (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 20 20)

def _get_BRBFCR_EL1_Type_INDIRECT (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 18 18)

def _get_BRBFCR_EL1_Type_LASTFAILED (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)

def _get_BRBFCR_EL1_Type_PAUSED (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _get_BRBFCR_EL1_Type_RTN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 19 19)

def DLR_write (value_name : (BitVec 32)) : SailM Unit := do
  let r : DLR_Type := value_name
  writeReg DLR_EL0 (Sail.BitVec.updateSubrange (← readReg DLR_EL0) 31 0 (BitVec.slice r 0 32))
  writeReg _DLR r

def undefined_DSPSR_EL0_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_DSPSR_EL0_Type (v : (BitVec 64)) : (BitVec 64) :=
  v

def undefined_DSPSR_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def Mk_DSPSR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v

def DSPSR_write (value_name : (BitVec 32)) : SailM Unit := do
  let r : DSPSR_Type := value_name
  writeReg DSPSR_EL0 (Sail.BitVec.updateSubrange (← readReg DSPSR_EL0) 31 0 (BitVec.slice r 0 32))
  writeReg _DSPSR r

def undefined_DSPSR2_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def Mk_DSPSR2_Type (v : (BitVec 32)) : (BitVec 32) :=
  v

def DSPSR2_write (value_name : (BitVec 32)) : SailM Unit := do
  let r : DSPSR2_Type := value_name
  writeReg DSPSR_EL0 (Sail.BitVec.updateSubrange (← readReg DSPSR_EL0) 63 32 (BitVec.slice r 0 32))
  writeReg _DSPSR2 r

def EDSCR_write (value_name : (BitVec 32)) : SailM Unit := do
  let r : EDSCR_Type := value_name
  writeReg MDCCSR_EL0 (Sail.BitVec.updateSubrange (← readReg MDCCSR_EL0) 30 29 (BitVec.slice r 29 2))
  writeReg _EDSCR r

def ExternalRealmInvasiveDebugEnabled (_ : Unit) : SailM Bool := do
  if ((! (← (HaveRME ()))) : Bool)
  then (pure false)
  else ((ExternalInvasiveDebugEnabled ()) <&&> (do (pure (BEq.beq (← readReg RLPIDEN) Signal_High))))

def ExternalRootInvasiveDebugEnabled (_ : Unit) : SailM Bool := do
  if ((! (← (HaveRME ()))) : Bool)
  then (pure false)
  else ((((ExternalInvasiveDebugEnabled ()) <&&> (do ((pure (! (← (HaveSecureEL2Ext ())))) <||> (do (ExternalSecureInvasiveDebugEnabled ()))))) <&&> (do (ExternalRealmInvasiveDebugEnabled ()))) <&&> (do (pure (BEq.beq (← readReg RTPIDEN) Signal_High))))

def HaveBRBEv1p1 (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_BRBEv1p1)

def BranchRecordAllowed (el : (BitVec 2)) : SailM Bool := do
  if ((← (ELUsingAArch32 el)) : Bool)
  then (pure false)
  else
  (do
  if (((_get_BRBFCR_EL1_Type_PAUSED (← readReg BRBFCR_EL1)) == 1#1) : Bool)
  then (pure false)
  else
  (do
  if ((←((pure (el == EL3)) <&&> (do
       (HaveBRBEv1p1 ())))) : Bool)
  then (pure ((_get_MDCR_EL3_Type_E3BREC (← readReg MDCR_EL3)) != (_get_MDCR_EL3_Type_E3BREW (← readReg MDCR_EL3))))
  else
  (do
  if ((←((pure (HaveEL EL3)) <&&> (do
       ((pure ((_get_MDCR_EL3_Type_SBRBE (← readReg MDCR_EL3)) == 0b00#2)) <||> (do
         ((pure (BEq.beq (← (CurrentSecurityState ())) SS_Secure)) <&&> (do
           (pure ((_get_MDCR_EL3_Type_SBRBE (← readReg MDCR_EL3)) == 0b01#2))))))))) : Bool)
  then (pure false)
  else
    (do
      let questionMark := el
      if ((questionMark == EL3) : Bool)
      then (pure false)
      else
      (do
      if ((questionMark == EL2) : Bool)
      then (pure ((_get_BRBCR_EL2_Type_E2BRE (← readReg BRBCR_EL2)) == 1#1))
      else
      (do
      if ((questionMark == EL1) : Bool)
      then (pure ((_get_BRBCR_EL1_Type_E1BRE (← readReg BRBCR_EL1)) == 1#1))
      else
      (do
      if ((questionMark == EL0) : Bool)
      then
        (do
          if ((←((EL2Enabled ()) <&&> (do
               (pure ((_get_HCR_EL2_Type_TGE (← readReg HCR_EL2)) == 1#1))))) : Bool)
          then (pure ((_get_BRBCR_EL2_Type_E0HBRE (← readReg BRBCR_EL2)) == 1#1))
          else (pure ((_get_BRBCR_EL1_Type_E0BRE (← readReg BRBCR_EL1)) == 1#1)))
      else (do (undefined_bool ())))))))))

def ELIsInHost (el : (BitVec 2)) : SailM Bool := do
  if ((←((pure (! (← (HaveVirtHostExt ())))) <||> (do
       (ELUsingAArch32 EL2)))) : Bool)
  then (pure false)
  else
    (do
      let questionMark := el
      if ((questionMark == EL3) : Bool)
      then (pure false)
      else
      (do
      if ((questionMark == EL2) : Bool)
      then ((EL2Enabled ()) <&&> (do (pure ((_get_HCR_EL2_Type_E2H (← readReg HCR_EL2)) == 1#1))))
      else
      (do
      if ((questionMark == EL1) : Bool)
      then (pure false)
      else
      (do
      if ((questionMark == EL0) : Bool)
      then ((EL2Enabled ()) <&&> (do (pure (((_get_HCR_EL2_Type_E2H (← readReg HCR_EL2)) +++ (_get_HCR_EL2_Type_TGE (← readReg HCR_EL2))) == 0b11#2))))
      else
        (do
          (Unreachable ())
          (undefined_bool ()))))))

def HavePACExt (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_PAuth)

def S1TranslationRegime (el : (BitVec 2)) : SailM (BitVec 2) := do
  if ((el != EL0) : Bool)
  then (pure el)
  else
  (do
  if ((←(((pure (HaveEL EL3)) <&&> (do
       (ELUsingAArch32 EL3))) <&&> (do
       (pure ((_get_SCR_Type_NS (← readReg SCR)) == 0#1))))) : Bool)
  then (pure EL3)
  else
  (do
  if ((←((HaveVirtHostExt ()) <&&> (do
       (ELIsInHost el)))) : Bool)
  then (pure EL2)
  else (pure EL1)))

def S1TranslationRegime__1 (_ : Unit) : SailM (BitVec 2) := do
  (S1TranslationRegime (← readReg PSTATE).EL)

def undefined_TCR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_TCR_EL1_Type_TBI0 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 37 37)

def _get_TCR_EL2_Type_TBI0 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 37 37)

def _get_TCR_EL1_Type_TBI1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 38 38)

def _get_TCR_EL2_Type_TBI1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 38 38)

def _get_TCR_EL1_Type_TBID0 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 51 51)

def _get_TCR_EL2_Type_TBID0 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 51 51)

def _get_TCR_EL1_Type_TBID1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 52 52)

def _get_TCR_EL2_Type_TBID1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 52 52)

def undefined_TCR_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_TCR_EL2_Type_TBI (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 20 20)

def _get_TCR_EL3_Type_TBI (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 20 20)

def _get_TCR_EL2_Type_TBID (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 29 29)

def _get_TCR_EL3_Type_TBID (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 29 29)

def undefined_TCR_EL3_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

/-- Type quantifiers: k_IsInstr : Bool -/
def EffectiveTBI (address : (BitVec 64)) (IsInstr : Bool) (el : (BitVec 2)) : SailM (BitVec 1) := do
  let tbi ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
  let tbid ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
  sail_assert (HaveEL el) "src/v8_base.sail:6080.21-6080.22"
  let regime ← (( do (S1TranslationRegime el) ) : SailM (BitVec 2) )
  sail_assert (! (← (ELUsingAArch32 regime))) "src/v8_base.sail:6082.43-6082.44"
  let (tbi, tbid) ← (( do
    let questionMark := regime
    let (tbi, tbid) ← (( do
      if ((questionMark == EL1) : Bool)
      then
        (do
          let tbi ← do
            if (((BitVec.join1 [(BitVec.access address 55)]) == 1#1) : Bool)
            then (pure (_get_TCR_EL1_Type_TBI1 (← readReg TCR_EL1)))
            else (pure (_get_TCR_EL1_Type_TBI0 (← readReg TCR_EL1)))
          let tbid ← (( do
            if ((← (HavePACExt ())) : Bool)
            then
              (do
                if (((BitVec.join1 [(BitVec.access address 55)]) == 1#1) : Bool)
                then (pure (_get_TCR_EL1_Type_TBID1 (← readReg TCR_EL1)))
                else (pure (_get_TCR_EL1_Type_TBID0 (← readReg TCR_EL1))))
            else (pure tbid) ) : SailM (BitVec 1) )
          (pure (tbi, tbid)))
      else
        (do
          let (tbi, tbid) ← (( do
            if ((questionMark == EL2) : Bool)
            then
              (do
                let (tbi, tbid) ← (( do
                  if ((←((HaveVirtHostExt ()) <&&> (do
                       (ELIsInHost el)))) : Bool)
                  then
                    (do
                      let tbi ← do
                        if (((BitVec.join1 [(BitVec.access address 55)]) == 1#1) : Bool)
                        then (pure (_get_TCR_EL2_Type_TBI1 (← readReg TCR_EL2)))
                        else (pure (_get_TCR_EL2_Type_TBI0 (← readReg TCR_EL2)))
                      let tbid ← (( do
                        if ((← (HavePACExt ())) : Bool)
                        then
                          (do
                            if (((BitVec.join1 [(BitVec.access address 55)]) == 1#1) : Bool)
                            then (pure (_get_TCR_EL2_Type_TBID1 (← readReg TCR_EL2)))
                            else (pure (_get_TCR_EL2_Type_TBID0 (← readReg TCR_EL2))))
                        else (pure tbid) ) : SailM (BitVec 1) )
                      (pure (tbi, tbid)))
                  else
                    (do
                      let tbi ← do (pure (_get_TCR_EL2_Type_TBI (← readReg TCR_EL2)))
                      let tbid ← (( do
                        if ((← (HavePACExt ())) : Bool)
                        then (do (pure (_get_TCR_EL2_Type_TBID (← readReg TCR_EL2))))
                        else (pure tbid) ) : SailM (BitVec 1) )
                      (pure (tbi, tbid))) ) : SailM ((BitVec 1) × (BitVec 1)) )
                (pure (tbi, tbid)))
            else
              (do
                let (tbi, tbid) ← (( do
                  if ((questionMark == EL3) : Bool)
                  then
                    (do
                      let tbi ← do (pure (_get_TCR_EL3_Type_TBI (← readReg TCR_EL3)))
                      let tbid ← (( do
                        if ((← (HavePACExt ())) : Bool)
                        then (do (pure (_get_TCR_EL3_Type_TBID (← readReg TCR_EL3))))
                        else (pure tbid) ) : SailM (BitVec 1) )
                      (pure (tbi, tbid)))
                  else (pure (tbi, tbid)) ) : SailM ((BitVec 1) × (BitVec 1)) )
                (pure (tbi, tbid))) ) : SailM ((BitVec 1) × (BitVec 1)) )
          (pure (tbi, tbid))) ) : SailM ((BitVec 1) × (BitVec 1)) )
    (pure (tbi, tbid)) ) : SailM ((BitVec 1) × (BitVec 1)) )
  if ((←((pure (tbi == 1#1)) <&&> (do
       (pure (((! (← (HavePACExt ()))) || (tbid == 0#1)) || (! IsInstr)))))) : Bool)
  then (pure 1#1)
  else (pure 0#1)

/-- Type quantifiers: k_IsInstr : Bool -/
def AddrTop (address : (BitVec 64)) (IsInstr : Bool) (el : (BitVec 2)) : SailM Int := do
  sail_assert (HaveEL el) "src/v8_base.sail:6128.21-6128.22"
  let regime ← (( do (S1TranslationRegime el) ) : SailM (BitVec 2) )
  if ((← (ELUsingAArch32 regime)) : Bool)
  then (pure 31)
  else
  (do
  if (((← (EffectiveTBI address IsInstr el)) == 1#1) : Bool)
  then (pure 55)
  else (pure 63))

def IsInHost (_ : Unit) : SailM Bool := do
  (ELIsInHost (← readReg PSTATE).EL)

def AArch64_BranchAddr (vaddress : (BitVec 64)) (el : (BitVec 2)) : SailM (BitVec 64) := do
  sail_assert (! (← (UsingAArch32 ()))) "src/v8_base.sail:6150.35-6150.36"
  let msbit ← do (AddrTop vaddress true el)
  if ((msbit == 63) : Bool)
  then (pure vaddress)
  else
    (do
      sail_assert ((0 ≤b msbit) && (msbit <b 64)) "src/v8_base.sail:6155.54-6155.55"
      if (((←((pure ((el == EL0) || (el == EL1))) <||> (do
             (IsInHost ())))) && ((BitVec.join1 [(BitVec.access vaddress msbit)]) == 1#1)) : Bool)
      then (pure (sign_extend (Sail.BitVec.extractLsb vaddress msbit 0) 64))
      else (pure (Sail.BitVec.zeroExtend (Sail.BitVec.extractLsb vaddress msbit 0) 64)))

def BRBEMispredictAllowed (_ : Unit) : SailM Bool := do
  if ((←((pure (HaveEL EL2)) <&&> (do
       (pure ((_get_BRBCR_EL2_Type_MPRED (← readReg BRBCR_EL2)) == 0#1))))) : Bool)
  then (pure false)
  else
  (do
  if (((_get_BRBCR_EL1_Type_MPRED (← readReg BRBCR_EL1)) == 0#1) : Bool)
  then (pure false)
  else (pure true))

def BRBCycleCountingEnabled (_ : Unit) : SailM Bool := do
  if ((←((pure (HaveEL EL2)) <&&> (do
       (pure ((_get_BRBCR_EL2_Type_CC (← readReg BRBCR_EL2)) == 0#1))))) : Bool)
  then (pure false)
  else
  (do
  if (((_get_BRBCR_EL1_Type_CC (← readReg BRBCR_EL1)) == 0#1) : Bool)
  then (pure false)
  else (pure true))

def BranchRawCycleCount (_ : Unit) : SailM Int := do
  let diff ← do (pure ((← readReg __cycle_count) -i (← readReg __last_cycle_count)))
  writeReg __last_cycle_count (← readReg __cycle_count)
  (pure diff)

def FirstBranchAfterProhibited (_ : Unit) : SailM Bool := do
  (pure (! (← readReg __last_branch_valid)))

def BranchEncCycleCount (_ : Unit) : SailM ((BitVec 1) × (BitVec 14)) := do
  let cc ← (( do (BranchRawCycleCount ()) ) : SailM Int )
  if ((←((pure (! (← (BRBCycleCountingEnabled ())))) <||> (do
       (FirstBranchAfterProhibited ())))) : Bool)
  then (pure (1#1, (Zeros (n := 14))))
  else
    (do
      let E ← (( do (undefined_bitvector 6) ) : SailM (BitVec 6) )
      let M ← (( do (undefined_bitvector 8) ) : SailM (BitVec 8) )
      let (E, M) ← (( do
        if ((cc <b (2 ^i 8)) : Bool)
        then
          (let E : (BitVec 6) := (Zeros (n := 6))
          let M : (BitVec 8) := (integer_subrange cc 7 0)
          (pure (E, M)))
        else
          (do
            let (E, M) ← (( do
              if ((cc ≥b (2 ^i 20)) : Bool)
              then
                (let E : (BitVec 6) := (Ones (n := 6))
                let M : (BitVec 8) := (Ones (n := 8))
                (pure (E, M)))
              else
                (do
                  let E : (BitVec 6) := (integer_subrange 1 5 0)
                  let (E, cc) ← (( do
                    let mut loop_vars := (E, cc)
                    while (λ (E, cc) => (cc ≥b (2 ^i 9))) loop_vars do
                      let (E, cc) := loop_vars
                      loop_vars :=
                        (let E : (BitVec 6) := (BitVec.addInt E 1)
                        let cc : Int := (fdiv_int cc 2)
                        (E, cc) : ((BitVec 6) × Int))
                    (pure loop_vars) ) : SailM ((BitVec 6) × Int) )
                  let cc := cc
                  let M : (BitVec 8) := (integer_subrange cc 7 0)
                  (pure (E, M))) ) : SailM ((BitVec 6) × (BitVec 8)) )
            (pure (E, M))) ) : SailM ((BitVec 6) × (BitVec 8)) )
      (pure (0#1, (E +++ M))))

def BranchMispredict (_ : Unit) : Bool :=
  false

/-- Type quantifiers: k_cond : Bool -/
def FilterBranchRecord (br : BranchType) (cond : Bool) : SailM Bool := SailME.run do
  let _ ← (( do
    match br with
    | .BranchType_DIRCALL => SailME.throw (← (do (pure ((_get_BRBFCR_EL1_Type_DIRCALL (← readReg BRBFCR_EL1)) != (_get_BRBFCR_EL1_Type_EnI (← readReg BRBFCR_EL1))))))
    | .BranchType_INDCALL => SailME.throw (← (do (pure ((_get_BRBFCR_EL1_Type_INDCALL (← readReg BRBFCR_EL1)) != (_get_BRBFCR_EL1_Type_EnI (← readReg BRBFCR_EL1))))))
    | .BranchType_RET => SailME.throw (← (do (pure ((_get_BRBFCR_EL1_Type_RTN (← readReg BRBFCR_EL1)) != (_get_BRBFCR_EL1_Type_EnI (← readReg BRBFCR_EL1))))))
    | .BranchType_DIR =>
      SailME.throw (← (do
          if (cond : Bool)
          then (pure ((_get_BRBFCR_EL1_Type_CONDDIR (← readReg BRBFCR_EL1)) != (_get_BRBFCR_EL1_Type_EnI (← readReg BRBFCR_EL1))))
          else (pure ((_get_BRBFCR_EL1_Type_DIRECT (← readReg BRBFCR_EL1)) != (_get_BRBFCR_EL1_Type_EnI (← readReg BRBFCR_EL1))))))
    | .BranchType_INDIR => SailME.throw (← (do (pure ((_get_BRBFCR_EL1_Type_INDIRECT (← readReg BRBFCR_EL1)) != (_get_BRBFCR_EL1_Type_EnI (← readReg BRBFCR_EL1))))))
    | _ => (Unreachable ()) ) : SailME Bool Unit )
  (pure false)

def HaveTME (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_TME)

def CurrentInstrSet (_ : Unit) : SailM InstrSet := do
  let result ← (( do (undefined_InstrSet ()) ) : SailM InstrSet )
  if ((← (UsingAArch32 ())) : Bool)
  then
    (do
      if (((← readReg PSTATE).T == 0#1) : Bool)
      then (pure InstrSet_A32)
      else (pure InstrSet_T32))
  else (pure InstrSet_A64)

def BadMode (mode : (BitVec 5)) : SailM Bool := do
  let valid_name ← (( do (undefined_bool ()) ) : SailM Bool )
  let valid_name : Bool :=
    let questionMark := mode
    if ((questionMark == M32_Monitor) : Bool)
    then (HaveAArch32EL EL3)
    else
    (if ((questionMark == M32_Hyp) : Bool)
    then (HaveAArch32EL EL2)
    else
    (if ((questionMark == M32_FIQ) : Bool)
    then (HaveAArch32EL EL1)
    else
    (if ((questionMark == M32_IRQ) : Bool)
    then (HaveAArch32EL EL1)
    else
    (if ((questionMark == M32_Svc) : Bool)
    then (HaveAArch32EL EL1)
    else
    (if ((questionMark == M32_Abort) : Bool)
    then (HaveAArch32EL EL1)
    else
    (if ((questionMark == M32_Undef) : Bool)
    then (HaveAArch32EL EL1)
    else
    (if ((questionMark == M32_System) : Bool)
    then (HaveAArch32EL EL1)
    else
    (if ((questionMark == M32_User) : Bool)
    then (HaveAArch32EL EL0)
    else false))))))))
  let valid_name := valid_name
  (pure (! valid_name))

/-- Type quantifiers: usr : Int, fiq : Int, irq : Int, svc : Int, abt : Int, und : Int, hyp : Int -/
def RBankSelect (mode : (BitVec 5)) (usr : Int) (fiq : Int) (irq : Int) (svc : Int) (abt : Int) (und : Int) (hyp : Int) : SailM Int := do
  let questionMark := mode
  if ((questionMark == M32_User) : Bool)
  then (pure usr)
  else
  (do
  if ((questionMark == M32_FIQ) : Bool)
  then (pure fiq)
  else
  (do
  if ((questionMark == M32_IRQ) : Bool)
  then (pure irq)
  else
  (do
  if ((questionMark == M32_Svc) : Bool)
  then (pure svc)
  else
  (do
  if ((questionMark == M32_Abort) : Bool)
  then (pure abt)
  else
  (do
  if ((questionMark == M32_Hyp) : Bool)
  then (pure hyp)
  else
  (do
  if ((questionMark == M32_Undef) : Bool)
  then (pure und)
  else
  (do
  if ((questionMark == M32_System) : Bool)
  then (pure usr)
  else
    (do
      sail_assert false "Pattern match failure at gen/sliced.sail:6255.18-6264.5"
      throw Error.Exit))))))))

/-- Type quantifiers: n : Nat, n ≥ 0 ∧ n ≤ 15 -/
def LookUpRIndex (n : Nat) (mode : (BitVec 5)) : SailM Int := do
  sail_assert ((n ≥b 0) && (n ≤b 14)) "src/v8_base.sail:6344.27-6344.28"
  match n with
  | 8 => (RBankSelect mode 8 24 8 8 8 8 8)
  | 9 => (RBankSelect mode 9 25 9 9 9 9 9)
  | 10 => (RBankSelect mode 10 26 10 10 10 10 10)
  | 11 => (RBankSelect mode 11 27 11 11 11 11 11)
  | 12 => (RBankSelect mode 12 28 12 12 12 12 12)
  | 13 => (RBankSelect mode 13 29 17 19 21 23 15)
  | 14 => (RBankSelect mode 14 30 16 18 20 22 14)
  | _ => (pure n)

def PC_read (_ : Unit) : SailM (BitVec 64) := do
  readReg _PC

def undefined_BRBIDR0_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_BRBIDR0_EL1_Type_NUMREC (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 7 0)

def GetBRBENumRecords (_ : Unit) : SailM Int := do
  sail_assert (←((pure ((BitVec.toNat (_get_BRBIDR0_EL1_Type_NUMREC (← readReg BRBIDR0_EL1))) == (BitVec.toNat 0x08#8))) <||> (do
    ((pure ((BitVec.toNat (_get_BRBIDR0_EL1_Type_NUMREC (← readReg BRBIDR0_EL1))) == (BitVec.toNat 0x10#8))) <||> (do
      ((pure ((BitVec.toNat (_get_BRBIDR0_EL1_Type_NUMREC (← readReg BRBIDR0_EL1))) == (BitVec.toNat 0x20#8))) <||> (do
        (pure ((BitVec.toNat (_get_BRBIDR0_EL1_Type_NUMREC (← readReg BRBIDR0_EL1))) == (BitVec.toNat 0x40#8)))))))))) "src/v8_base.sail:6426.176-6426.177"
  (__IMPDEF_integer "Number of BRB records")

def UpdateBranchRecordBuffer (ccu : (BitVec 1)) (cc : (BitVec 14)) (lastfailed : (BitVec 1)) (transactional : (BitVec 1)) (branch_type : (BitVec 6)) (el : (BitVec 2)) (mispredict : (BitVec 1)) (valid_name : (BitVec 2)) (source_address : (BitVec 64)) (target_address : (BitVec 64)) : SailM Unit := do
  let loop_i_lower := 1
  let loop_i_upper ← do (pure ((← (GetBRBENumRecords ())) -i 1))
  let mut loop_vars := ()
  for i in [loop_i_upper:loop_i_lower:-1]i do
    let () := loop_vars
    loop_vars ← do
      sail_assert (i <b 64) "src/v8_base.sail:6440.39-6440.40"
      writeReg Records_SRC (vectorUpdate (← readReg Records_SRC) i (GetElem?.getElem! (← readReg Records_SRC) (i -i 1)))
      writeReg Records_TGT (vectorUpdate (← readReg Records_TGT) i (GetElem?.getElem! (← readReg Records_TGT) (i -i 1)))
      writeReg Records_INF (vectorUpdate (← readReg Records_INF) i (GetElem?.getElem! (← readReg Records_INF) (i -i 1)))
  (pure loop_vars)
  writeReg Records_INF (vectorUpdate (← readReg Records_INF) 0 (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg Records_INF) 0) 46 46 ccu))
  writeReg Records_INF (vectorUpdate (← readReg Records_INF) 0 (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg Records_INF) 0) 45 32 cc))
  writeReg Records_INF (vectorUpdate (← readReg Records_INF) 0 (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg Records_INF) 0) 7 6 el))
  writeReg Records_INF (vectorUpdate (← readReg Records_INF) 0 (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg Records_INF) 0) 1 0 valid_name))
  writeReg Records_INF (vectorUpdate (← readReg Records_INF) 0 (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg Records_INF) 0) 16 16 transactional))
  writeReg Records_INF (vectorUpdate (← readReg Records_INF) 0 (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg Records_INF) 0) 17 17 lastfailed))
  writeReg Records_INF (vectorUpdate (← readReg Records_INF) 0 (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg Records_INF) 0) 5 5 mispredict))
  writeReg Records_INF (vectorUpdate (← readReg Records_INF) 0 (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg Records_INF) 0) 13 8 branch_type))
  writeReg Records_SRC (vectorUpdate (← readReg Records_SRC) 0 (Mk_BRBSRCType source_address))
  writeReg Records_TGT (vectorUpdate (← readReg Records_TGT) 0 (Mk_BRBTGTType target_address))

/-- Type quantifiers: k_cond : Bool -/
def BRBEBranch (br_type : BranchType) (cond : Bool) (target_address : (BitVec 64)) : SailM Unit := do
  let branch_valid ← (( do (BranchRecordAllowed (← readReg PSTATE).EL) ) : SailM Bool )
  let _ ← (( do
    if ((←((pure branch_valid) <&&> (do
         (FilterBranchRecord br_type cond)))) : Bool)
    then
      (do
        let branch_type ← (( do (undefined_bitvector 6) ) : SailM (BitVec 6) )
        let branch_type ← (( do
          match br_type with
          | .BranchType_DIR =>
            (if (cond : Bool)
            then (pure 0b001000#6)
            else (pure 0b000000#6))
          | .BranchType_INDIR => (pure 0b000001#6)
          | .BranchType_DIRCALL => (pure 0b000010#6)
          | .BranchType_INDCALL => (pure 0b000011#6)
          | .BranchType_RET => (pure 0b000101#6)
          | _ =>
            (do
              (Unreachable ())
              (pure branch_type)) ) : SailM (BitVec 6) )
        let ccu ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
        let cc ← (( do (undefined_bitvector 14) ) : SailM (BitVec 14) )
        let (cc, ccu) ← (( do
          let (tup__0, tup__1) ← do (BranchEncCycleCount ())
          let ccu : (BitVec 1) := tup__0
          let cc : (BitVec 14) := tup__1
          (pure (cc, ccu)) ) : SailM ((BitVec 14) × (BitVec 1)) )
        let lastfailed ← (( do
          if ((← (HaveTME ())) : Bool)
          then (pure (_get_BRBFCR_EL1_Type_LASTFAILED (← readReg BRBFCR_EL1)))
          else (pure 0#1) ) : SailM (BitVec 1) )
        let transactional ← (( do
          if ((←((HaveTME ()) <&&> (do
               (pure ((← readReg TSTATE).depth >b 0))))) : Bool)
          then (pure 1#1)
          else (pure 0#1) ) : SailM (BitVec 1) )
        let el ← (( do (pure (← readReg PSTATE).EL) ) : SailM (BitVec 2) )
        let mispredict ← (( do
          if (((← (BRBEMispredictAllowed ())) && (BranchMispredict ())) : Bool)
          then (pure 1#1)
          else (pure 0#1) ) : SailM (BitVec 1) )
        (UpdateBranchRecordBuffer ccu cc lastfailed transactional branch_type el mispredict 0b11#2 (← (PC_read ())) target_address)
        writeReg BRBFCR_EL1 (Sail.BitVec.updateSubrange (← readReg BRBFCR_EL1) 6 6 0#1)
        (PMUEvent PMU_EVENT_BRB_FILTRATE))
    else (pure ()) ) : SailM Unit )
  writeReg __last_branch_valid branch_valid

def HaveBRBExt (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_BRBE)

def HaveStatisticalProfiling (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_SPE)

def undefined_PMSIDR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_PMSIDR_EL1_Type_PBT (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 24 24)

def undefined_PMSCR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_PMSCR_EL1_Type_E0SPE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _get_PMSCR_EL1_Type_E1SPE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def undefined_PMSCR_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_PMSCR_EL2_Type_E0HSPE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _get_PMSCR_EL2_Type_E2SPE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def undefined_PMBLIMITR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_PMBSR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_PMBSR_EL1_Type_S (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 17 17)

/-- Type quantifiers: width : Nat, width ≥ 0 -/
def ConstrainUnpredictableBits (which : Unpredictable) (width : Nat) : SailM (Constraint × (BitVec width)) := do
  (pure ((← (undefined_Constraint ())), (← (undefined_bitvector width))))

def ProfilingBufferOwner (_ : Unit) : SailM (SecurityState × (BitVec 2)) := do
  let owning_ss ← (( do (undefined_SecurityState ()) ) : SailM SecurityState )
  let owning_ss ← (( do
    if ((HaveEL EL3) : Bool)
    then
      (do
        let state_bits ← (( do (undefined_bitvector 3) ) : SailM (BitVec 3) )
        let state_bits ← (( do
          if ((← (HaveRME ())) : Bool)
          then
            (do
              let state_bits ← do (pure ((_get_MDCR_EL3_Type_NSPBE (← readReg MDCR_EL3)) +++ (_get_MDCR_EL3_Type_NSPB (← readReg MDCR_EL3))))
              if ((←((pure (let b__0 := state_bits
                   if (((Sail.BitVec.extractLsb b__0 2 1) == (0b10#2 : (BitVec 2))) : Bool)
                   then true
                   else false : Bool)) <||> (do
                   (pure ((! (← (HaveSecureEL2Ext ()))) && (let b__1 := state_bits
                       if (((Sail.BitVec.extractLsb b__1 2 1) == (0b00#2 : (BitVec 2))) : Bool)
                       then true
                       else false : Bool)))))) : Bool)
              then
                (do
                  let (_, __tup_1) ← do (ConstrainUnpredictableBits Unpredictable_RESERVEDNSxB 3)
                  (pure __tup_1))
              else (pure state_bits))
          else (do (pure (0#1 +++ (_get_MDCR_EL3_Type_NSPB (← readReg MDCR_EL3))))) ) : SailM (BitVec 3) )
        let b__2 := state_bits
        if (((Sail.BitVec.extractLsb b__2 2 1) == (0b00#2 : (BitVec 2))) : Bool)
        then (pure SS_Secure)
        else
        (if (((Sail.BitVec.extractLsb b__2 2 1) == (0b01#2 : (BitVec 2))) : Bool)
        then (pure SS_NonSecure)
        else
        (if (((Sail.BitVec.extractLsb b__2 2 1) == (0b11#2 : (BitVec 2))) : Bool)
        then (pure SS_Realm)
        else (pure owning_ss))))
    else
      (do
        if ((← (SecureOnlyImplementation ())) : Bool)
        then (pure SS_Secure)
        else (pure SS_NonSecure)) ) : SailM SecurityState )
  let owning_el ← (( do (undefined_bitvector 2) ) : SailM (BitVec 2) )
  let owning_el ← (( do
    if ((←((pure (HaveEL EL2)) <&&> (do
         ((pure (bne owning_ss SS_Secure)) <||> (do
           (IsSecureEL2Enabled ())))))) : Bool)
    then
      (do
        if (((_get_MDCR_EL2_Type_E2PB (← readReg MDCR_EL2)) == 0b00#2) : Bool)
        then (pure EL2)
        else (pure EL1))
    else (pure EL1) ) : SailM (BitVec 2) )
  (pure (owning_ss, owning_el))

def ProfilingBufferEnabled (_ : Unit) : SailM Bool := do
  let owning_el ← (( do (undefined_bitvector 2) ) : SailM (BitVec 2) )
  let owning_ss ← (( do (undefined_SecurityState ()) ) : SailM SecurityState )
  if ((! (← (HaveStatisticalProfiling ()))) : Bool)
  then (pure false)
  else
    (do
      let (owning_el, owning_ss) ← (( do
        let (tup__0, tup__1) ← do (ProfilingBufferOwner ())
        let owning_ss : SecurityState := tup__0
        let owning_el : (BitVec 2) := tup__1
        (pure (owning_el, owning_ss)) ) : SailM ((BitVec 2) × SecurityState) )
      let state_bits ← (( do (undefined_bitvector 2) ) : SailM (BitVec 2) )
      let state_bits ← (( do
        if ((← (HaveRME ())) : Bool)
        then (do (pure ((_get_SCR_EL3_Type_NSE (← readReg SCR_EL3)) +++ (← (EffectiveSCR_EL3_NS ())))))
        else (do (pure (0#1 +++ (_get_SCR_EL3_Type_NS (← readReg SCR_EL3))))) ) : SailM (BitVec 2) )
      let state_match ← (( do (undefined_bool ()) ) : SailM Bool )
      let state_match : Bool :=
        match owning_ss with
        | .SS_Secure => (state_bits == 0b00#2)
        | .SS_NonSecure => (state_bits == 0b01#2)
        | .SS_Realm => (state_bits == 0b11#2)
        | _ => state_match
      (((pure ((! (← (ELUsingAArch32 owning_el))) && state_match)) <&&> (do
        (pure ((_get_PMBLIMITR_EL1_Type_E (← readReg PMBLIMITR_EL1)) == 1#1)))) <&&> (do
        (pure ((_get_PMBSR_EL1_Type_S (← readReg PMBSR_EL1)) == 0#1)))))

def StatisticalProfilingEnabled__1 (el : (BitVec 2)) : SailM Bool := do
  let owning_el ← (( do (undefined_bitvector 2) ) : SailM (BitVec 2) )
  let owning_ss ← (( do (undefined_SecurityState ()) ) : SailM SecurityState )
  if ((←(((pure (! (← (HaveStatisticalProfiling ())))) <||> (do
       (UsingAArch32 ()))) <||> (do
       (pure (! (← (ProfilingBufferEnabled ()))))))) : Bool)
  then (pure false)
  else
    (do
      let tge_set ← (( do ((EL2Enabled ()) <&&> (do (pure ((_get_HCR_EL2_Type_TGE (← readReg HCR_EL2)) == 1#1)))) ) : SailM Bool )
      let (owning_el, owning_ss) ← (( do
        let (tup__0, tup__1) ← do (ProfilingBufferOwner ())
        let owning_ss : SecurityState := tup__0
        let owning_el : (BitVec 2) := tup__1
        (pure (owning_el, owning_ss)) ) : SailM ((BitVec 2) × SecurityState) )
      if ((←((pure (((BitVec.toNat owning_el) <b (BitVec.toNat el)) || (tge_set && (owning_el == EL1)))) <||> (do
           (pure (bne owning_ss (← (SecurityStateAtEL el))))))) : Bool)
      then (pure false)
      else
        (do
          let spe_bit ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
          let spe_bit ← (( do
            let questionMark := el
            if ((questionMark == EL3) : Bool)
            then
              (do
                (Unreachable ())
                (pure spe_bit))
            else
            (do
            if ((questionMark == EL2) : Bool)
            then (do (pure (_get_PMSCR_EL2_Type_E2SPE (← readReg PMSCR_EL2))))
            else
            (do
            if ((questionMark == EL1) : Bool)
            then (do (pure (_get_PMSCR_EL1_Type_E1SPE (← readReg PMSCR_EL1))))
            else
            (do
            if ((questionMark == EL0) : Bool)
            then
              (do
                if (tge_set : Bool)
                then (pure (_get_PMSCR_EL2_Type_E0HSPE (← readReg PMSCR_EL2)))
                else (pure (_get_PMSCR_EL1_Type_E0SPE (← readReg PMSCR_EL1))))
            else (pure spe_bit)))) ) : SailM (BitVec 1) )
          (pure (spe_bit == 1#1))))

def StatisticalProfilingEnabled (_ : Unit) : SailM Bool := do
  (StatisticalProfilingEnabled__1 (← readReg PSTATE).EL)

/-- Type quantifiers: k_N : Nat, k_conditional : Bool, k_is_isb : Bool, k_taken_flag : Bool, k_N ≥ 0 -/
def SPEBranch__1 (target : (BitVec k_N)) (branch_type : BranchType) (conditional : Bool) (taken_flag : Bool) (is_isb : Bool) : SailM Unit := do
  let is_direct ← (( do (undefined_bool ()) ) : SailM Bool )
  let collect_prev_br ← (( do (undefined_bool ()) ) : SailM Bool )
  let collect_prev_br_eret ← (( do (__IMPDEF_boolean "SPE prev br on eret") ) : SailM Bool )
  let collect_prev_br_exception ← (( do (__IMPDEF_boolean "SPE prev br on exception") ) : SailM Bool )
  let collect_prev_br_isb ← (( do (__IMPDEF_boolean "SPE prev br on isb") ) : SailM Bool )
  let collect_prev_br : Bool :=
    match branch_type with
    | .BranchType_EXCEPTION => collect_prev_br_exception
    | .BranchType_ERET => collect_prev_br_eret
    | _ => ((! is_isb) || collect_prev_br_isb)
  let collect_prev_br := collect_prev_br
  let _ ← (( do
    if (((←(((pure taken_flag) <&&> (do
           (pure (! (IsZero (_get_PMSIDR_EL1_Type_PBT (← readReg PMSIDR_EL1))))))) <&&> (do
           (StatisticalProfilingEnabled ())))) && collect_prev_br) : Bool)
    then
      (do
        let _ ← (( do
          if ((← readReg SPESampleInFlight) : Bool)
          then
            (do
              let previous_target ← (( do readReg SPESamplePreviousBranchAddress ) : SailM (BitVec 64) )
              writeReg SPESampleAddress (vectorUpdate (← readReg SPESampleAddress) SPEAddrPosPrevBranchTarget (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg SPESampleAddress) SPEAddrPosPrevBranchTarget) 63 0 (Sail.BitVec.extractLsb previous_target 63 0)))
              let previous_branch_valid ← (( do readReg SPESamplePreviousBranchAddressValid ) : SailM Bool )
              writeReg SPESampleAddressValid (vectorUpdate (← readReg SPESampleAddressValid) SPEAddrPosPrevBranchTarget previous_branch_valid))
          else (pure ()) ) : SailM Unit )
        sail_assert (55 <b (Sail.BitVec.length target)) "src/v8_base.sail:6728.34-6728.35"
        writeReg SPESamplePreviousBranchAddress (Sail.BitVec.updateSubrange (← readReg SPESamplePreviousBranchAddress) 55 0 (Sail.BitVec.extractLsb target 55 0))
        let ns ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
        let nse ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
        let (ns, nse) ← (( do
          match (← (CurrentSecurityState ())) with
          | .SS_Secure =>
            (let ns : (BitVec 1) := 0#1
            let nse : (BitVec 1) := 0#1
            (pure (ns, nse)))
          | .SS_NonSecure =>
            (let ns : (BitVec 1) := 1#1
            let nse : (BitVec 1) := 0#1
            (pure (ns, nse)))
          | .SS_Realm =>
            (let ns : (BitVec 1) := 1#1
            let nse : (BitVec 1) := 1#1
            (pure (ns, nse)))
          | _ =>
            (do
              (Unreachable ())
              (pure (ns, nse))) ) : SailM ((BitVec 1) × (BitVec 1)) )
        writeReg SPESamplePreviousBranchAddress (BitVec.update (← readReg SPESamplePreviousBranchAddress) 63 (Bit ns))
        writeReg SPESamplePreviousBranchAddress (BitVec.update (← readReg SPESamplePreviousBranchAddress) 60 (Bit nse))
        writeReg SPESamplePreviousBranchAddress (Sail.BitVec.updateSubrange (← readReg SPESamplePreviousBranchAddress) 62 61 (← readReg PSTATE).EL)
        writeReg SPESamplePreviousBranchAddressValid true)
    else (pure ()) ) : SailM Unit )
  if ((! (← (StatisticalProfilingEnabled ()))) : Bool)
  then
    (do
      if (taken_flag : Bool)
      then writeReg SPESamplePreviousBranchAddressValid false
      else (pure ()))
  else
    (do
      if ((← readReg SPESampleInFlight) : Bool)
      then
        (do
          let is_direct : Bool := ((BEq.beq branch_type BranchType_DIR) || (BEq.beq branch_type BranchType_DIRCALL))
          writeReg SPESampleClass 0b10#2
          writeReg SPESampleSubclass (BitVec.update (← readReg SPESampleSubclass) 1
            (Bit
              (if (is_direct : Bool)
              then 0#1
              else 1#1)))
          writeReg SPESampleSubclass (BitVec.update (← readReg SPESampleSubclass) 0
            (Bit
              (if (conditional : Bool)
              then 1#1
              else 0#1)))
          writeReg SPESampleOpType OpType_Branch
          let _ ← (( do
            if (taken_flag : Bool)
            then
              (do
                sail_assert (55 <b (Sail.BitVec.length target)) "src/v8_base.sail:6767.38-6767.39"
                writeReg SPESampleAddress (vectorUpdate (← readReg SPESampleAddress) SPEAddrPosBranchTarget (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg SPESampleAddress) SPEAddrPosBranchTarget) 55 0 (Sail.BitVec.extractLsb target 55 0)))
                let ns ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
                let nse ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
                let (ns, nse) ← (( do
                  match (← (CurrentSecurityState ())) with
                  | .SS_Secure =>
                    (let ns : (BitVec 1) := 0#1
                    let nse : (BitVec 1) := 0#1
                    (pure (ns, nse)))
                  | .SS_NonSecure =>
                    (let ns : (BitVec 1) := 1#1
                    let nse : (BitVec 1) := 0#1
                    (pure (ns, nse)))
                  | .SS_Realm =>
                    (let ns : (BitVec 1) := 1#1
                    let nse : (BitVec 1) := 1#1
                    (pure (ns, nse)))
                  | _ =>
                    (do
                      (Unreachable ())
                      (pure (ns, nse))) ) : SailM ((BitVec 1) × (BitVec 1)) )
                writeReg SPESampleAddress (vectorUpdate (← readReg SPESampleAddress) SPEAddrPosBranchTarget (BitVec.update (GetElem?.getElem! (← readReg SPESampleAddress) SPEAddrPosBranchTarget) 63 (Bit ns)))
                writeReg SPESampleAddress (vectorUpdate (← readReg SPESampleAddress) SPEAddrPosBranchTarget (BitVec.update (GetElem?.getElem! (← readReg SPESampleAddress) SPEAddrPosBranchTarget) 60 (Bit nse)))
                writeReg SPESampleAddress (vectorUpdate (← readReg SPESampleAddress) SPEAddrPosBranchTarget (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg SPESampleAddress) SPEAddrPosBranchTarget) 62 61 (← readReg PSTATE).EL))
                writeReg SPESampleAddressValid (vectorUpdate (← readReg SPESampleAddressValid) SPEAddrPosBranchTarget true))
            else (pure ()) ) : SailM Unit )
          writeReg SPESampleEvents (BitVec.update (← readReg SPESampleEvents) 6
            (Bit
              (if ((! taken_flag) : Bool)
              then 1#1
              else 0#1))))
      else (pure ()))

/-- Type quantifiers: k_N : Nat, k_conditional : Bool, k_taken_flag : Bool, k_N ≥ 0 -/
def SPEBranch (target : (BitVec k_N)) (branch_type : BranchType) (conditional : Bool) (taken_flag : Bool) : SailM Unit := do
  let is_isb : Bool := false
  (SPEBranch__1 target branch_type conditional taken_flag is_isb)

def Hint_Branch (hint : BranchType) : SailM Unit := do
  writeReg Branchtypetaken hint

/-- Type quantifiers: k_N : Nat, k_branch_conditional : Bool, k_N ≥ 0 -/
def BranchTo (target : (BitVec k_N)) (branch_type : BranchType) (branch_conditional : Bool) : SailM Unit := do
  (Hint_Branch branch_type)
  let _ ← (( do
    if (((Sail.BitVec.length target) == 32) : Bool)
    then
      (do
        sail_assert (← (UsingAArch32 ())) "src/v8_base.sail:6804.29-6804.30"
        writeReg _PC (Sail.BitVec.zeroExtend target 64))
    else
      (do
        sail_assert (←((pure ((Sail.BitVec.length target) == 64)) <&&> (do
          (pure (! (← (UsingAArch32 ()))))))) "src/v8_base.sail:6807.50-6807.51"
        let target_vaddress ← (( do (AArch64_BranchAddr (Sail.BitVec.extractLsb target 63 0) (← readReg PSTATE).EL) ) : SailM (BitVec 64) )
        let _ ← (( do
          if (((← (HaveBRBExt ())) && ((BEq.beq branch_type BranchType_DIR) || ((BEq.beq branch_type BranchType_INDIR) || ((BEq.beq branch_type BranchType_DIRCALL) || ((BEq.beq branch_type BranchType_INDCALL) || (BEq.beq branch_type BranchType_RET)))))) : Bool)
          then (BRBEBranch branch_type branch_conditional target_vaddress)
          else (pure ()) ) : SailM Unit )
        let branch_taken : Bool := true
        let _ ← (( do
          if ((← (HaveStatisticalProfiling ())) : Bool)
          then (SPEBranch target branch_type branch_conditional branch_taken)
          else (pure ()) ) : SailM Unit )
        let _ : Unit := (sail_branch_announce 64 target_vaddress)
        writeReg _PC target_vaddress) ) : SailM Unit )
  writeReg __BranchTaken true

/-- Type quantifiers: x : Int -/
def FloorPow2 (x : Int) : SailM Nat := do
  sail_assert (x ≥b 0) "src/v8_base.sail:6832.17-6832.18"
  let n : Nat := 1
  if ((x == 0) : Bool)
  then (pure 0)
  else
    (do
      let n ← (( do
        let mut loop_vars := n
        while (λ n => (x ≥b (2 ^i n))) loop_vars do
          let n := loop_vars
          loop_vars := ((n +i 1) : Int)
        (pure loop_vars) ) : SailM Int )
      let n := n
      let r := (2 ^i (n -i 1))
      sail_assert (r ≥b 0) "src/v8_base.sail:6842.17-6842.18"
      (pure r))

/-- Type quantifiers: x : Int -/
def CeilPow2 (x : Int) : SailM Nat := do
  if ((x == 0) : Bool)
  then (pure 0)
  else
  (do
  if ((x == 1) : Bool)
  then (pure 2)
  else (pure ((← (FloorPow2 (x -i 1))) *i 2)))

/-- Type quantifiers: x : Int -/
def IsPow2 (x : Int) : SailM Bool := do
  if ((x ≤b 0) : Bool)
  then (pure false)
  else (pure ((← (FloorPow2 x)) == (← (CeilPow2 x))))

def MaxImplementedVL (_ : Unit) : Int :=
  MAX_VL

/-- Type quantifiers: nbits_in : Int -/
def ImplementedSVEVectorLength (nbits_in : Int) : SailM Int := SailME.run do
  let maxbits := (MaxImplementedVL ())
  sail_assert (←((pure ((128 ≤b maxbits) && (maxbits ≤b 2048))) <&&> (do
    (IsPow2 maxbits)))) "src/v8_base.sail:6873.63-6873.64"
  let nbits : Int := (Min.min nbits_in maxbits)
  sail_assert (((128 ≤b nbits) && (nbits ≤b 2048)) && ((Align_int nbits 128) == nbits)) "src/v8_base.sail:6875.70-6875.71"
  let nbits ← (( do
    let mut loop_vars := nbits
    while (λ nbits => (nbits >b 128)) loop_vars do
      let nbits := loop_vars
      loop_vars ← do
        if ((← (IsPow2 nbits)) : Bool)
        then
          SailME.throw (← (do
              let nbits := nbits
              sail_assert (((((nbits == 128) || (nbits == 256)) || (nbits == 512)) || (nbits == 1024)) || (nbits == 2048)) "src/v8_base.sail:6879.44-6879.45"
              (pure nbits)))
        else (pure (nbits -i 128))
    (pure loop_vars) ) : SailME Int Int )
  let nbits := nbits
  sail_assert (((((nbits == 128) || (nbits == 256)) || (nbits == 512)) || (nbits == 1024)) || (nbits == 2048)) "src/v8_base.sail:6885.36-6885.37"
  (pure nbits)

def undefined_ZCR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_ZCR_EL1_Type_LEN (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)

def _get_SMCR_EL1_Type_LEN (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)

def _get_SMCR_EL2_Type_LEN (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)

def _get_SMCR_EL3_Type_LEN (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)

def _get_ZCR_EL2_Type_LEN (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)

def _get_ZCR_EL3_Type_LEN (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)

def undefined_ZCR_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_ZCR_EL3_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def CurrentNSVL_read (_ : Unit) : SailM Int := do
  let vl ← (( do (undefined_int ()) ) : SailM Int )
  let vl ← (( do
    if ((←((pure ((← readReg PSTATE).EL == EL1)) <||> (do
         ((pure ((← readReg PSTATE).EL == EL0)) <&&> (do
           (pure (! (← (IsInHost ()))))))))) : Bool)
    then (do (pure (BitVec.toNat (_get_ZCR_EL1_Type_LEN (← readReg ZCR_EL1)))))
    else (pure vl) ) : SailM Int )
  let vl ← (( do
    if ((←((pure ((← readReg PSTATE).EL == EL2)) <||> (do
         ((pure ((← readReg PSTATE).EL == EL0)) <&&> (do
           (IsInHost ())))))) : Bool)
    then (do (pure (BitVec.toNat (_get_ZCR_EL2_Type_LEN (← readReg ZCR_EL2)))))
    else
    (do
    if ((←(((pure ((← readReg PSTATE).EL == EL0)) <||> (do
         (pure ((← readReg PSTATE).EL == EL1)))) <&&> (do
         (EL2Enabled ())))) : Bool)
    then (do (pure (Min.min vl (BitVec.toNat (_get_ZCR_EL2_Type_LEN (← readReg ZCR_EL2))))))
    else (pure vl)) ) : SailM Int )
  let vl ← (( do
    if (((← readReg PSTATE).EL == EL3) : Bool)
    then (do (pure (BitVec.toNat (_get_ZCR_EL3_Type_LEN (← readReg ZCR_EL3)))))
    else
    (do
    if ((HaveEL EL3) : Bool)
    then (do (pure (Min.min vl (BitVec.toNat (_get_ZCR_EL3_Type_LEN (← readReg ZCR_EL3))))))
    else (pure vl)) ) : SailM Int )
  let vl : Int := ((vl +i 1) *i 128)
  let vl ← do (ImplementedSVEVectorLength vl)
  (pure vl)

def MaxImplementedSVL (_ : Unit) : SailM Int := do
  readReg __max_implemented_smeveclen

/-- Type quantifiers: nbits : Int -/
def SupportedPowerTwoSVL (nbits : Int) : Bool :=
  true

/-- Type quantifiers: nbits_in : Int -/
def ImplementedSMEVectorLength (nbits_in : Int) : SailM Int := SailME.run do
  let maxbits ← do (MaxImplementedSVL ())
  sail_assert (((((maxbits == 128) || (maxbits == 256)) || (maxbits == 512)) || (maxbits == 1024)) || (maxbits == 2048)) "src/v8_base.sail:6932.38-6932.39"
  let nbits : Int := (Min.min nbits_in maxbits)
  sail_assert (((128 ≤b nbits) && (nbits ≤b 2048)) && ((Align_int nbits 128) == nbits)) "src/v8_base.sail:6934.70-6934.71"
  let nbits ← (( do
    let mut loop_vars := nbits
    while (λ nbits => (nbits >b 128)) loop_vars do
      let nbits := loop_vars
      loop_vars ← do
        if (((← (IsPow2 nbits)) && (SupportedPowerTwoSVL nbits)) : Bool)
        then
          SailME.throw (← (do
              let nbits := nbits
              sail_assert (((((nbits == 128) || (nbits == 256)) || (nbits == 512)) || (nbits == 1024)) || (nbits == 2048)) "src/v8_base.sail:6938.44-6938.45"
              (pure nbits)))
        else (pure (nbits -i 128))
    (pure loop_vars) ) : SailME Int Int )
  let nbits : Int := 128
  let nbits ← (( do
    let mut loop_vars_1 := nbits
    while (λ nbits => (nbits <b maxbits)) loop_vars_1 do
      let nbits := loop_vars_1
      loop_vars_1 ← do
        if ((SupportedPowerTwoSVL nbits) : Bool)
        then
          SailME.throw (← (do
              let nbits := nbits
              sail_assert (((((nbits == 128) || (nbits == 256)) || (nbits == 512)) || (nbits == 1024)) || (nbits == 2048)) "src/v8_base.sail:6947.44-6947.45"
              (pure nbits)))
        else (pure (nbits *i 2))
    (pure loop_vars_1) ) : SailME Int Int )
  (pure maxbits)

def undefined_SMCR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_SMCR_EL1_Type_FA64 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 31 31)

def _get_SMCR_EL2_Type_FA64 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 31 31)

def _get_SMCR_EL3_Type_FA64 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 31 31)

def undefined_SMCR_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_SMCR_EL3_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def CurrentSVL_read (_ : Unit) : SailM Int := do
  let vl ← (( do (undefined_int ()) ) : SailM Int )
  let vl ← (( do
    if ((←((pure ((← readReg PSTATE).EL == EL1)) <||> (do
         ((pure ((← readReg PSTATE).EL == EL0)) <&&> (do
           (pure (! (← (IsInHost ()))))))))) : Bool)
    then (do (pure (BitVec.toNat (_get_SMCR_EL1_Type_LEN (← readReg SMCR_EL1)))))
    else (pure vl) ) : SailM Int )
  let vl ← (( do
    if ((←((pure ((← readReg PSTATE).EL == EL2)) <||> (do
         ((pure ((← readReg PSTATE).EL == EL0)) <&&> (do
           (IsInHost ())))))) : Bool)
    then (do (pure (BitVec.toNat (_get_SMCR_EL2_Type_LEN (← readReg SMCR_EL2)))))
    else
    (do
    if ((←(((pure ((← readReg PSTATE).EL == EL0)) <||> (do
         (pure ((← readReg PSTATE).EL == EL1)))) <&&> (do
         (EL2Enabled ())))) : Bool)
    then (do (pure (Min.min vl (BitVec.toNat (_get_SMCR_EL2_Type_LEN (← readReg SMCR_EL2))))))
    else (pure vl)) ) : SailM Int )
  let vl ← (( do
    if (((← readReg PSTATE).EL == EL3) : Bool)
    then (do (pure (BitVec.toNat (_get_SMCR_EL3_Type_LEN (← readReg SMCR_EL3)))))
    else
    (do
    if ((HaveEL EL3) : Bool)
    then (do (pure (Min.min vl (BitVec.toNat (_get_SMCR_EL3_Type_LEN (← readReg SMCR_EL3))))))
    else (pure vl)) ) : SailM Int )
  let vl : Int := ((vl +i 1) *i 128)
  let vl ← do (ImplementedSMEVectorLength vl)
  (pure vl)

def HaveSME (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_SME)

def CurrentVL_read (_ : Unit) : SailM Int := do
  let SVL ← do (CurrentSVL_read ())
  if ((←((HaveSME ()) <&&> (do
       (pure ((← readReg PSTATE).SM == 1#1))))) : Bool)
  then (pure SVL)
  else (CurrentNSVL_read ())

/-- Type quantifiers: width : Nat, width ≥ 0 -/
def FFR_set (width : Nat) (value_name : (BitVec width)) : SailM Unit := do
  let VL ← do (CurrentVL_read ())
  sail_assert (width == (Int.ediv VL 8)) "src/v8_base.sail:7006.30-7006.31"
  if ((← (ConstrainUnpredictableBool Unpredictable_SVEZEROUPPER)) : Bool)
  then writeReg _FFR (Sail.BitVec.zeroExtend value_name MAX_PL)
  else writeReg _FFR (Sail.BitVec.updateSubrange (← readReg _FFR) (width -i 1) 0 value_name)

def undefined_GCSPR_EL0_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_GCSPR_EL0_Type (v : (BitVec 64)) : (BitVec 64) :=
  v

def undefined_GCSPR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_GCSPR_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v

def undefined_GCSPR_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_GCSPR_EL2_Type (v : (BitVec 64)) : (BitVec 64) :=
  v

def undefined_GCSPR_EL3_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_GCSPR_EL3_Type (v : (BitVec 64)) : (BitVec 64) :=
  v

def HaveGCS (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_GCS)

def undefined_CPACR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_CPACR_EL1_Type_FPEN (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 21 20)

def _get_CPTR_EL2_Type_FPEN (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 21 20)

def _get_CPACR_EL1_Type_SMEN (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 25 24)

def _get_CPTR_EL2_Type_SMEN (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 25 24)

def _get_CPACR_EL1_Type_ZEN (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 17 16)

def _get_CPTR_EL2_Type_ZEN (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 17 16)

def undefined_CPTR_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_CPTR_EL2_Type_TFP (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 10 10)

def _get_CPTR_EL3_Type_TFP (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 10 10)

def _get_CPTR_EL2_Type_TSM (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 12 12)

def _get_CPTR_EL2_Type_TZ (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)

def undefined_CPTR_EL3_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_CPTR_EL3_Type_ESM (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 12 12)

def _get_CPTR_EL3_Type_EZ (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)

def AArch64_IsFPEnabled (el : (BitVec 2)) : SailM Bool := SailME.run do
  let _ ← (( do
    if ((←((pure ((el == EL0) || (el == EL1))) <&&> (do
         (pure (! (← (IsInHost ()))))))) : Bool)
    then
      (do
        let disabled ← (( do (undefined_bool ()) ) : SailME Bool Bool )
        let disabled ← (( do
          let b__0 ← do (pure (_get_CPACR_EL1_Type_FPEN (← readReg CPACR_EL1)))
          if (((Sail.BitVec.extractLsb b__0 0 0) == (0#1 : (BitVec 1))) : Bool)
          then (pure true)
          else
          (if ((b__0 == (0b01#2 : (BitVec 2))) : Bool)
          then (pure (el == EL0))
          else (pure false)) ) : SailME Bool Bool )
        let disabled := disabled
        if (disabled : Bool)
        then SailME.throw (false : Bool)
        else (pure ()))
    else (pure ()) ) : SailME Bool Unit )
  let _ ← (( do
    if ((←((pure ((el == EL0) || ((el == EL1) || (el == EL2)))) <&&> (do
         (EL2Enabled ())))) : Bool)
    then
      (do
        if ((←((HaveVirtHostExt ()) <&&> (do
             (pure ((_get_HCR_EL2_Type_E2H (← readReg HCR_EL2)) == 1#1))))) : Bool)
        then
          (do
            let disabled ← (( do (undefined_bool ()) ) : SailME Bool Bool )
            let disabled ← (( do
              let b__2 ← do (pure (_get_CPTR_EL2_Type_FPEN (← readReg CPTR_EL2)))
              if (((Sail.BitVec.extractLsb b__2 0 0) == (0#1 : (BitVec 1))) : Bool)
              then (pure true)
              else
              (do
              if ((b__2 == (0b01#2 : (BitVec 2))) : Bool)
              then (do ((pure (el == EL0)) <&&> (do (pure ((_get_HCR_EL2_Type_TGE (← readReg HCR_EL2)) == 1#1)))))
              else (pure false)) ) : SailME Bool Bool )
            let disabled := disabled
            if (disabled : Bool)
            then SailME.throw (false : Bool)
            else (pure ()))
        else
        (do
        if (((_get_CPTR_EL2_Type_TFP (← readReg CPTR_EL2)) == 1#1) : Bool)
        then SailME.throw (false : Bool)
        else (pure ())))
    else (pure ()) ) : SailME Bool Unit )
  let _ ← (( do
    if ((HaveEL EL3) : Bool)
    then
      (do
        if (((_get_CPTR_EL3_Type_TFP (← readReg CPTR_EL3)) == 1#1) : Bool)
        then SailME.throw (false : Bool)
        else (pure ()))
    else (pure ()) ) : SailME Bool Unit )
  (pure true)

def undefined_CPACR_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def _get_CPACR_Type_cp10 (v : (BitVec 32)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 21 20)

def _get_NSACR_Type_cp10 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 10 10)

def CPACR_read__1 (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _CPACR ) : SailM CPACR_Type )
  (pure (Sail.BitVec.updateSubrange r 31 0 (BitVec.slice (← readReg CPACR_EL1) 0 32)))

def undefined_HCPTR_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def _get_HCPTR_Type_TCP10 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 10 10)

def HCPTR_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _HCPTR ) : SailM HCPTR_Type )
  (pure (Sail.BitVec.updateSubrange r 31 0 (BitVec.slice (← readReg CPTR_EL2) 0 32)))

def undefined_NSACR_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def AArch32_IsFPEnabled (el : (BitVec 2)) : SailM Bool := SailME.run do
  if ((←((pure (el == EL0)) <&&> (do
       (pure (! (← (ELUsingAArch32 EL1))))))) : Bool)
  then (AArch64_IsFPEnabled el)
  else
    (do
      let _ ← (( do
        if ((←(((pure (HaveEL EL3)) <&&> (do
             (ELUsingAArch32 EL3))) <&&> (do
             (pure (BEq.beq (← (CurrentSecurityState ())) SS_NonSecure))))) : Bool)
        then
          (do
            if (((_get_NSACR_Type_cp10 (← readReg NSACR)) == 0#1) : Bool)
            then SailME.throw (false : Bool)
            else (pure ()))
        else (pure ()) ) : SailME Bool Unit )
      let _ ← (( do
        if (((el == EL0) || (el == EL1)) : Bool)
        then
          (do
            let disabled ← (( do (undefined_bool ()) ) : SailME Bool Bool )
            let disabled ← (( do
              match ((_get_CPACR_Type_cp10 (← (CPACR_read__1 ()))) : BitVec 2) with
              | 0b00 => (pure true)
              | 0b01 => (pure (el == EL0))
              | 0b10 => (do (ConstrainUnpredictableBool Unpredictable_RESCPACR))
              | _ => (pure false) ) : SailME Bool Bool )
            let disabled := disabled
            if (disabled : Bool)
            then SailME.throw (false : Bool)
            else (pure ()))
        else (pure ()) ) : SailME Bool Unit )
      let _ ← (( do
        if ((←((pure ((el == EL0) || ((el == EL1) || (el == EL2)))) <&&> (do
             (EL2Enabled ())))) : Bool)
        then
          (do
            if ((! (← (ELUsingAArch32 EL2))) : Bool)
            then SailME.throw (← (do (AArch64_IsFPEnabled EL2)))
            else
            (do
            if (((_get_HCPTR_Type_TCP10 (← (HCPTR_read ()))) == 1#1) : Bool)
            then SailME.throw (false : Bool)
            else (pure ())))
        else (pure ()) ) : SailME Bool Unit )
      let _ ← (( do
        if ((←((pure (HaveEL EL3)) <&&> (do
             (pure (! (← (ELUsingAArch32 EL3))))))) : Bool)
        then
          (do
            if (((_get_CPTR_EL3_Type_TFP (← readReg CPTR_EL3)) == 1#1) : Bool)
            then SailME.throw (false : Bool)
            else (pure ()))
        else (pure ()) ) : SailME Bool Unit )
      (pure true))

def IsFPEnabled (el : (BitVec 2)) : SailM Bool := do
  if ((← (ELUsingAArch32 el)) : Bool)
  then (AArch32_IsFPEnabled el)
  else (AArch64_IsFPEnabled el)

def HaveSVE (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_SVE)

def IsOriginalSVEEnabled (el : (BitVec 2)) : SailM Bool := SailME.run do
  let disabled ← (( do (undefined_bool ()) ) : SailME Bool Bool )
  if ((← (ELUsingAArch32 el)) : Bool)
  then (pure false)
  else
    (do
      let disabled ← (( do
        if ((←((pure ((el == EL0) || (el == EL1))) <&&> (do
             (pure (! (← (IsInHost ()))))))) : Bool)
        then
          (do
            let disabled ← (( do
              let b__0 ← do (pure (_get_CPACR_EL1_Type_ZEN (← readReg CPACR_EL1)))
              if (((Sail.BitVec.extractLsb b__0 0 0) == (0#1 : (BitVec 1))) : Bool)
              then (pure true)
              else
              (if ((b__0 == (0b01#2 : (BitVec 2))) : Bool)
              then (pure (el == EL0))
              else (pure false)) ) : SailME Bool Bool )
            let _ ← (( do
              if (disabled : Bool)
              then SailME.throw (false : Bool)
              else (pure ()) ) : SailME Bool Unit )
            (pure disabled))
        else (pure disabled) ) : SailME Bool Bool )
      let _ ← (( do
        if ((←((pure ((el == EL0) || ((el == EL1) || (el == EL2)))) <&&> (do
             (EL2Enabled ())))) : Bool)
        then
          (do
            if ((←((HaveVirtHostExt ()) <&&> (do
                 (pure ((_get_HCR_EL2_Type_E2H (← readReg HCR_EL2)) == 1#1))))) : Bool)
            then
              (do
                let disabled ← (( do
                  let b__2 ← do (pure (_get_CPTR_EL2_Type_ZEN (← readReg CPTR_EL2)))
                  if (((Sail.BitVec.extractLsb b__2 0 0) == (0#1 : (BitVec 1))) : Bool)
                  then (pure true)
                  else
                  (do
                  if ((b__2 == (0b01#2 : (BitVec 2))) : Bool)
                  then (do ((pure (el == EL0)) <&&> (do (pure ((_get_HCR_EL2_Type_TGE (← readReg HCR_EL2)) == 1#1)))))
                  else (pure false)) ) : SailME Bool Bool )
                if (disabled : Bool)
                then SailME.throw (false : Bool)
                else (pure ()))
            else
            (do
            if (((_get_CPTR_EL2_Type_TZ (← readReg CPTR_EL2)) == 1#1) : Bool)
            then SailME.throw (false : Bool)
            else (pure ())))
        else (pure ()) ) : SailME Bool Unit )
      let _ ← (( do
        if ((HaveEL EL3) : Bool)
        then
          (do
            if (((_get_CPTR_EL3_Type_EZ (← readReg CPTR_EL3)) == 0#1) : Bool)
            then SailME.throw (false : Bool)
            else (pure ()))
        else (pure ()) ) : SailME Bool Unit )
      (pure true))

def IsSMEEnabled (el : (BitVec 2)) : SailM Bool := SailME.run do
  let disabled ← (( do (undefined_bool ()) ) : SailME Bool Bool )
  if ((← (ELUsingAArch32 el)) : Bool)
  then (pure false)
  else
    (do
      let disabled ← (( do
        if ((←((pure ((el == EL0) || (el == EL1))) <&&> (do
             (pure (! (← (IsInHost ()))))))) : Bool)
        then
          (do
            let disabled ← (( do
              let b__0 ← do (pure (_get_CPACR_EL1_Type_SMEN (← readReg CPACR_EL1)))
              if (((Sail.BitVec.extractLsb b__0 0 0) == (0#1 : (BitVec 1))) : Bool)
              then (pure true)
              else
              (if ((b__0 == (0b01#2 : (BitVec 2))) : Bool)
              then (pure (el == EL0))
              else (pure false)) ) : SailME Bool Bool )
            let _ ← (( do
              if (disabled : Bool)
              then SailME.throw (false : Bool)
              else (pure ()) ) : SailME Bool Unit )
            (pure disabled))
        else (pure disabled) ) : SailME Bool Bool )
      let _ ← (( do
        if ((←((pure ((el == EL0) || ((el == EL1) || (el == EL2)))) <&&> (do
             (EL2Enabled ())))) : Bool)
        then
          (do
            if ((←((HaveVirtHostExt ()) <&&> (do
                 (pure ((_get_HCR_EL2_Type_E2H (← readReg HCR_EL2)) == 1#1))))) : Bool)
            then
              (do
                let disabled ← (( do
                  let b__2 ← do (pure (_get_CPTR_EL2_Type_SMEN (← readReg CPTR_EL2)))
                  if (((Sail.BitVec.extractLsb b__2 0 0) == (0#1 : (BitVec 1))) : Bool)
                  then (pure true)
                  else
                  (do
                  if ((b__2 == (0b01#2 : (BitVec 2))) : Bool)
                  then (do ((pure (el == EL0)) <&&> (do (pure ((_get_HCR_EL2_Type_TGE (← readReg HCR_EL2)) == 1#1)))))
                  else (pure false)) ) : SailME Bool Bool )
                if (disabled : Bool)
                then SailME.throw (false : Bool)
                else (pure ()))
            else
            (do
            if (((_get_CPTR_EL2_Type_TSM (← readReg CPTR_EL2)) == 1#1) : Bool)
            then SailME.throw (false : Bool)
            else (pure ())))
        else (pure ()) ) : SailME Bool Unit )
      let _ ← (( do
        if ((HaveEL EL3) : Bool)
        then
          (do
            if (((_get_CPTR_EL3_Type_ESM (← readReg CPTR_EL3)) == 0#1) : Bool)
            then SailME.throw (false : Bool)
            else (pure ()))
        else (pure ()) ) : SailME Bool Unit )
      (pure true))

def IsSVEEnabled (el : (BitVec 2)) : SailM Bool := do
  if ((←((HaveSME ()) <&&> (do
       (pure ((← readReg PSTATE).SM == 1#1))))) : Bool)
  then (IsSMEEnabled el)
  else
  (do
  if ((← (HaveSVE ())) : Bool)
  then (IsOriginalSVEEnabled el)
  else (pure false))

/-- Type quantifiers: n : Int, width : Nat, width ≥ 0 -/
def P_set (n : Int) (width : Nat) (value_name : (BitVec width)) : SailM Unit := do
  let VL ← do (CurrentVL_read ())
  sail_assert ((n ≥b 0) && (n ≤b 31)) "src/v8_base.sail:7362.27-7362.28"
  sail_assert (width == (Int.ediv VL 8)) "src/v8_base.sail:7363.30-7363.31"
  if ((← (ConstrainUnpredictableBool Unpredictable_SVEZEROUPPER)) : Bool)
  then
    (do
      sail_assert ((0 ≤b n) && (n <b 16)) "src/v8_base.sail:7365.46-7365.47"
      writeReg _P (vectorUpdate (← readReg _P) n (Sail.BitVec.zeroExtend value_name MAX_PL)))
  else
    (do
      sail_assert ((0 ≤b n) && (n <b 16)) "src/v8_base.sail:7368.46-7368.47"
      writeReg _P (vectorUpdate (← readReg _P) n (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg _P) n) (width -i 1) 0 value_name)))

def SP_set (value_name : (BitVec 64)) : SailM Unit := do
  if (((← readReg PSTATE).SP == 0#1) : Bool)
  then writeReg SP_EL0 value_name
  else
    (do
      let questionMark ← do (pure (← readReg PSTATE).EL)
      if ((questionMark == EL0) : Bool)
      then writeReg SP_EL0 value_name
      else
      (do
      if ((questionMark == EL1) : Bool)
      then writeReg SP_EL1 value_name
      else
      (do
      if ((questionMark == EL2) : Bool)
      then writeReg SP_EL2 value_name
      else
      (do
      if ((questionMark == EL3) : Bool)
      then writeReg SP_EL3 value_name
      else (pure ())))))

/-- Type quantifiers: n : Int, width : Nat, List.elem width [8, 16, 32, 64, 128] -/
def V_set (n : Int) (width : Nat) (value_name : (BitVec width)) : SailM Unit := do
  let VL ← do (CurrentVL_read ())
  sail_assert ((n ≥b 0) && (n ≤b 31)) "src/v8_base.sail:7420.27-7420.28"
  sail_assert ((width == 8) || ((width == 16) || ((width == 32) || ((width == 64) || (width == 128))))) "src/v8_base.sail:7421.78-7421.79"
  let vlen ← do
    if ((← (IsSVEEnabled (← readReg PSTATE).EL)) : Bool)
    then (pure VL)
    else (pure 128)
  if ((← (ConstrainUnpredictableBool Unpredictable_SVEZEROUPPER)) : Bool)
  then writeReg _Z (vectorUpdate (← readReg _Z) n (Sail.BitVec.zeroExtend value_name MAX_VL))
  else writeReg _Z (vectorUpdate (← readReg _Z) n (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg _Z) n) (vlen -i 1) 0 (Sail.BitVec.zeroExtend value_name vlen)))

/-- Type quantifiers: n : Int, width : Nat, List.elem width [32, 64] -/
def X_set (n : Int) (width : Nat) (value_name : (BitVec width)) : SailM Unit := do
  sail_assert ((n ≥b 0) && (n ≤b 31)) "src/v8_base.sail:7435.27-7435.28"
  sail_assert ((width == 32) || (width == 64)) "src/v8_base.sail:7436.36-7436.37"
  if ((n != 31) : Bool)
  then (set_R n (Sail.BitVec.zeroExtend value_name 64))
  else (pure ())

/-- Type quantifiers: n : Int, width : Nat, width ≥ 0 -/
def Z_set (n : Int) (width : Nat) (value_name : (BitVec width)) : SailM Unit := do
  let VL ← do (CurrentVL_read ())
  sail_assert ((n ≥b 0) && (n ≤b 31)) "src/v8_base.sail:7448.27-7448.28"
  sail_assert (width == VL) "src/v8_base.sail:7449.22-7449.23"
  if ((← (ConstrainUnpredictableBool Unpredictable_SVEZEROUPPER)) : Bool)
  then writeReg _Z (vectorUpdate (← readReg _Z) n (Sail.BitVec.zeroExtend value_name MAX_VL))
  else writeReg _Z (vectorUpdate (← readReg _Z) n (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg _Z) n) (width -i 1) 0 value_name))

/-- Type quantifiers: pl : Nat, vl : Nat, (is_VL vl) ∧ (is_PL pl) -/
def RestoreTransactionCheckpointParameterised (vl : Nat) (pl : Nat) : SailM Unit := do
  sail_assert ((((((((((((((((vl == 128) || (vl == 256)) || (vl == 384)) || (vl == 512)) || (vl == 640)) || (vl == 768)) || (vl == 896)) || (vl == 1024)) || (vl == 1152)) || (vl == 1280)) || (vl == 1408)) || (vl == 1536)) || (vl == 1664)) || (vl == 1792)) || (vl == 1920)) || (vl == 2048)) "src/v8_base.sail:7461.237-7461.238"
  (SP_set (← readReg TSTATE).SP)
  writeReg ICC_PMR_EL1 (Mk_ICC_PMR_EL1_Type (← readReg TSTATE).ICC_PMR_EL1)
  let split_vec ← do (pure (← readReg TSTATE).nzcv)
  writeReg PSTATE { (← readReg PSTATE) with N := (Sail.BitVec.extractLsb split_vec 3 3) }
  writeReg PSTATE { (← readReg PSTATE) with Z := (Sail.BitVec.extractLsb split_vec 2 2) }
  writeReg PSTATE { (← readReg PSTATE) with C := (Sail.BitVec.extractLsb split_vec 1 1) }
  writeReg PSTATE { (← readReg PSTATE) with V := (Sail.BitVec.extractLsb split_vec 0 0) }
  let split_vec ← do (pure ((← readReg TSTATE).D +++ ((← readReg TSTATE).A +++ ((← readReg TSTATE).I +++ (← readReg TSTATE).F))))
  writeReg PSTATE { (← readReg PSTATE) with D := (Sail.BitVec.extractLsb split_vec 3 3) }
  writeReg PSTATE { (← readReg PSTATE) with A := (Sail.BitVec.extractLsb split_vec 2 2) }
  writeReg PSTATE { (← readReg PSTATE) with I := (Sail.BitVec.extractLsb split_vec 1 1) }
  writeReg PSTATE { (← readReg PSTATE) with F := (Sail.BitVec.extractLsb split_vec 0 0) }
  let loop_n_lower := 0
  let loop_n_upper := 30
  let mut loop_vars := ()
  for n in [loop_n_lower:loop_n_upper:1]i do
    let () := loop_vars
    loop_vars ← do (X_set n 64 (GetElem?.getElem! (← readReg TSTATE).X n))
  (pure loop_vars)
  let _ ← (( do
    if ((← (IsFPEnabled (← readReg PSTATE).EL)) : Bool)
    then
      (do
        let _ ← (( do
          if ((← (IsSVEEnabled (← readReg PSTATE).EL)) : Bool)
          then
            (do
              let loop_n_lower := 0
              let loop_n_upper := 31
              let mut loop_vars_2 := ()
              for n in [loop_n_lower:loop_n_upper:1]i do
                let () := loop_vars_2
                loop_vars_2 ← do (Z_set n vl (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg TSTATE).Z n) (vl -i 1) 0))
              (pure loop_vars_2)
              let loop_n_lower := 0
              let loop_n_upper := 15
              let mut loop_vars_3 := ()
              for n in [loop_n_lower:loop_n_upper:1]i do
                let () := loop_vars_3
                loop_vars_3 ← do (P_set n pl (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg TSTATE).P n) (pl -i 1) 0))
              (pure loop_vars_3)
              (FFR_set pl (Sail.BitVec.extractLsb (← readReg TSTATE).FFR (pl -i 1) 0)))
          else
            (do
              let loop_n_lower := 0
              let loop_n_upper := 31
              let mut loop_vars_1 := ()
              for n in [loop_n_lower:loop_n_upper:1]i do
                let () := loop_vars_1
                loop_vars_1 ← do (V_set n 128 (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg TSTATE).Z n) 127 0))
              (pure loop_vars_1)) ) : SailM Unit )
        writeReg FPCR (Mk_FPCR_Type (← readReg TSTATE).FPCR)
        writeReg FPSR (Mk_FPSR_Type (← readReg TSTATE).FPSR))
    else (pure ()) ) : SailM Unit )
  if ((← (HaveGCS ())) : Bool)
  then
    (do
      let questionMark ← do (pure (← readReg PSTATE).EL)
      if ((questionMark == EL0) : Bool)
      then writeReg GCSPR_EL0 (Mk_GCSPR_EL0_Type (← readReg TSTATE).GCSPR_ELx)
      else
      (do
      if ((questionMark == EL1) : Bool)
      then writeReg GCSPR_EL1 (Mk_GCSPR_EL1_Type (← readReg TSTATE).GCSPR_ELx)
      else
      (do
      if ((questionMark == EL2) : Bool)
      then writeReg GCSPR_EL2 (Mk_GCSPR_EL2_Type (← readReg TSTATE).GCSPR_ELx)
      else
      (do
      if ((questionMark == EL3) : Bool)
      then writeReg GCSPR_EL3 (Mk_GCSPR_EL3_Type (← readReg TSTATE).GCSPR_ELx)
      else (pure ())))))
  else (pure ())

def RestoreTransactionCheckpoint (_ : Unit) : SailM Unit := do
  let VL ← do (CurrentVL_read ())
  let VL := VL
  match VL with
  | 128 => (RestoreTransactionCheckpointParameterised VL (Int.ediv VL 8))
  | 256 => (RestoreTransactionCheckpointParameterised VL (Int.ediv VL 8))
  | 512 => (RestoreTransactionCheckpointParameterised VL (Int.ediv VL 8))
  | 1024 => (RestoreTransactionCheckpointParameterised VL (Int.ediv VL 8))
  | 2048 => (RestoreTransactionCheckpointParameterised VL (Int.ediv VL 8))
  | _ => sail_assert false "src/v8_base.sail:7561.22-7561.23"

/-- Type quantifiers: processorid : Int -/
def ClearExclusiveLocal (processorid : Int) : Unit :=
  ()

def DiscardTransactionalWrites (_ : Unit) : Unit :=
  ()

def ProcessorID (_ : Unit) : Int :=
  0

/-- Type quantifiers: k_interrupt : Bool, k_retry : Bool -/
def FailTransaction__1 (cause : TMFailure) (retry : Bool) (interrupt : Bool) (reason : (BitVec 15)) : SailM Unit := do
  sail_assert ((! retry) || (! interrupt)) "src/v8_base.sail:7577.48-7577.49"
  let _ ← (( do
    if ((←((HaveBRBExt ()) <&&> (do
         (BranchRecordAllowed (← readReg PSTATE).EL)))) : Bool)
    then writeReg BRBFCR_EL1 (Sail.BitVec.updateSubrange (← readReg BRBFCR_EL1) 6 6 1#1)
    else (pure ()) ) : SailM Unit )
  let _ : Unit := (DiscardTransactionalWrites ())
  let _ ← (( do
    if ((bne cause TMFailure_TRIVIAL) : Bool)
    then (RestoreTransactionCheckpoint ())
    else (pure ()) ) : SailM Unit )
  let _ : Unit := (ClearExclusiveLocal (ProcessorID ()))
  let result : (BitVec 64) := (Zeros (n := 64))
  let result : (BitVec 64) :=
    (BitVec.update result 23
      (Bit
        (if (interrupt : Bool)
        then 1#1
        else 0#1)))
  let result : (BitVec 64) :=
    (BitVec.update result 15
      (Bit
        (if ((retry && (! interrupt)) : Bool)
        then 1#1
        else 0#1)))
  let result : (BitVec 64) :=
    match cause with
    | .TMFailure_TRIVIAL => (BitVec.update result 24 (Bit 1#1))
    | .TMFailure_DBG => (BitVec.update result 22 (Bit 1#1))
    | .TMFailure_NEST => (BitVec.update result 21 (Bit 1#1))
    | .TMFailure_SIZE => (BitVec.update result 20 (Bit 1#1))
    | .TMFailure_ERR => (BitVec.update result 19 (Bit 1#1))
    | .TMFailure_IMP => (BitVec.update result 18 (Bit 1#1))
    | .TMFailure_MEM => (BitVec.update result 17 (Bit 1#1))
    | .TMFailure_CNCL =>
      (let result : (BitVec 64) := (BitVec.update result 16 (Bit 1#1))
      (Sail.BitVec.updateSubrange result 14 0 reason))
  writeReg TSTATE { (← readReg TSTATE) with depth := 0 }
  (X_set (← readReg TSTATE).Rt 64 result)
  let branch_conditional : Bool := false
  (BranchTo (← readReg TSTATE).nPC BranchType_TMFAIL branch_conditional)
  (EndOfInstruction ())

/-- Type quantifiers: k_retry : Bool -/
def FailTransaction (cause : TMFailure) (retry : Bool) : SailM Unit := do
  (FailTransaction__1 cause retry false (Zeros (n := 15)))

def HaveBTIExt (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_BTI)

def HaveDITExt (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_DIT)

def HaveFeatNMI (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_NMI)

def HaveMTEExt (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_MTE)

def HavePANExt (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_PAN)

def HaveSSBSExt (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_SSBS)

def HaveUAOExt (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_UAO)

/-- Type quantifiers: N : Nat, List.elem N [32, 64] -/
def GetPSRFromPSTATE (targetELState : ExceptionalOccurrenceTargetState) (N : Nat) : SailM (BitVec N) := do
  let _ ← (( do
    if (((← (UsingAArch32 ())) && (BEq.beq targetELState AArch32_NonDebugState)) : Bool)
    then sail_assert (N == 32) "src/v8_base.sail:7671.22-7671.23"
    else sail_assert (N == 64) "src/v8_base.sail:7673.22-7673.23" ) : SailM Unit )
  let spsr : (BitVec N) := (Zeros (n := N))
  let spsr ← do (pure (Sail.BitVec.updateSubrange spsr 31 28 ((← readReg PSTATE).N +++ ((← readReg PSTATE).Z +++ ((← readReg PSTATE).C +++ (← readReg PSTATE).V)))))
  let spsr ← (( do
    if ((← (HavePANExt ())) : Bool)
    then (do (pure (BitVec.update spsr 22 (Bit (← readReg PSTATE).PAN))))
    else (pure spsr) ) : SailM (BitVec N) )
  let spsr ← do (pure (BitVec.update spsr 20 (Bit (← readReg PSTATE).IL)))
  if (((← readReg PSTATE).nRW == 1#1) : Bool)
  then
    (do
      let spsr ← do (pure (BitVec.update spsr 27 (Bit (← readReg PSTATE).Q)))
      let spsr ← do (pure (Sail.BitVec.updateSubrange spsr 26 25 (Sail.BitVec.extractLsb (← readReg PSTATE).IT 1 0)))
      let spsr ← (( do
        if ((← (HaveSSBSExt ())) : Bool)
        then (do (pure (BitVec.update spsr 23 (Bit (← readReg PSTATE).SSBS))))
        else (pure spsr) ) : SailM (BitVec N) )
      let spsr ← (( do
        if ((← (HaveDITExt ())) : Bool)
        then
          (do
            if ((BEq.beq targetELState AArch32_NonDebugState) : Bool)
            then (do (pure (BitVec.update spsr 21 (Bit (← readReg PSTATE).DIT))))
            else (do (pure (BitVec.update spsr 24 (Bit (← readReg PSTATE).DIT)))))
        else (pure spsr) ) : SailM (BitVec N) )
      let spsr ← (( do
        if (((BEq.beq targetELState AArch64_NonDebugState) || (BEq.beq targetELState DebugState)) : Bool)
        then (do (pure (BitVec.update spsr 21 (Bit (← readReg PSTATE).SS))))
        else (pure spsr) ) : SailM (BitVec N) )
      let spsr ← do (pure (Sail.BitVec.updateSubrange spsr 19 16 (← readReg PSTATE).GE))
      let spsr ← do (pure (Sail.BitVec.updateSubrange spsr 15 10 (Sail.BitVec.extractLsb (← readReg PSTATE).IT 7 2)))
      let spsr ← do (pure (BitVec.update spsr 9 (Bit (← readReg PSTATE).E)))
      let spsr ← do (pure (Sail.BitVec.updateSubrange spsr 8 6 ((← readReg PSTATE).A +++ ((← readReg PSTATE).I +++ (← readReg PSTATE).F))))
      let spsr ← do (pure (BitVec.update spsr 5 (Bit (← readReg PSTATE).T)))
      sail_assert ((BitVec.join1 [(BitVec.access (← readReg PSTATE).M 4)]) == (← readReg PSTATE).nRW) "src/v8_base.sail:7702.42-7702.43"
      (pure (Sail.BitVec.updateSubrange spsr 4 0 (← readReg PSTATE).M)))
  else
    (do
      let spsr ← (( do
        if ((← (HaveMTEExt ())) : Bool)
        then (do (pure (BitVec.update spsr 25 (Bit (← readReg PSTATE).TCO))))
        else (pure spsr) ) : SailM (BitVec N) )
      let spsr ← (( do
        if ((← (HaveGCS ())) : Bool)
        then
          (do
            sail_assert (34 <b N) "src/v8_base.sail:7709.38-7709.39"
            (pure (BitVec.update spsr 34 (Bit (← readReg PSTATE).EXLOCK))))
        else (pure spsr) ) : SailM (BitVec N) )
      let spsr ← (( do
        if ((← (HaveDITExt ())) : Bool)
        then (do (pure (BitVec.update spsr 24 (Bit (← readReg PSTATE).DIT))))
        else (pure spsr) ) : SailM (BitVec N) )
      let spsr ← (( do
        if ((← (HaveUAOExt ())) : Bool)
        then (do (pure (BitVec.update spsr 23 (Bit (← readReg PSTATE).UAO))))
        else (pure spsr) ) : SailM (BitVec N) )
      let spsr ← do (pure (BitVec.update spsr 21 (Bit (← readReg PSTATE).SS)))
      let spsr ← (( do
        if ((← (HaveFeatNMI ())) : Bool)
        then (do (pure (BitVec.update spsr 13 (Bit (← readReg PSTATE).ALLINT))))
        else (pure spsr) ) : SailM (BitVec N) )
      let spsr ← (( do
        if ((← (HaveSSBSExt ())) : Bool)
        then (do (pure (BitVec.update spsr 12 (Bit (← readReg PSTATE).SSBS))))
        else (pure spsr) ) : SailM (BitVec N) )
      let spsr ← (( do
        if ((← (HaveBTIExt ())) : Bool)
        then (do (pure (Sail.BitVec.updateSubrange spsr 11 10 (← readReg PSTATE).BTYPE)))
        else (pure spsr) ) : SailM (BitVec N) )
      let spsr ← do (pure (Sail.BitVec.updateSubrange spsr 9 6 ((← readReg PSTATE).D +++ ((← readReg PSTATE).A +++ ((← readReg PSTATE).I +++ (← readReg PSTATE).F)))))
      let spsr ← do (pure (BitVec.update spsr 4 (Bit (← readReg PSTATE).nRW)))
      let spsr ← do (pure (Sail.BitVec.updateSubrange spsr 3 2 (← readReg PSTATE).EL))
      (pure (BitVec.update spsr 0 (Bit (← readReg PSTATE).SP))))

def Havev8p9Debug (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_Debugv8p9)

/-- Type quantifiers: N : Nat, N ≥ 0 -/
def ThisInstrAddr (N : Nat) : SailM (BitVec N) := do
  sail_assert (←((pure (N == 64)) <||> (do
    ((pure (N == 32)) <&&> (do
      (UsingAArch32 ())))))) "src/v8_base.sail:7747.45-7747.46"
  (pure (Sail.BitVec.extractLsb (← readReg _PC) (N -i 1) 0))

def UpdateEDSCRFields (_ : Unit) : SailM Unit := do
  let ss ← (( do (undefined_SecurityState ()) ) : SailM SecurityState )
  if ((! (← (Halted ()))) : Bool)
  then
    (do
      (EDSCR_write (_update_EDSCR_Type_EL (← (EDSCR_read ())) 0b00#2))
      let _ ← (( do
        if ((← (HaveRME ())) : Bool)
        then
          (do
            (EDSCR_write
              (_update_EDSCR_Type_SDD (← (EDSCR_read ()))
                (← (do
                  if ((← (ExternalRootInvasiveDebugEnabled ())) : Bool)
                  then (pure 0#1)
                  else (pure 1#1)))))
            let __tmp ← (( do (EDSCR_read ()) ) : SailM EDSCR_Type )
            let __tmp ← (( do
              let split_vec ← do (__UNKNOWN_bits 2)
              let __tmp : EDSCR_Type := (Sail.BitVec.updateSubrange __tmp 15 15 (Sail.BitVec.extractLsb split_vec 1 1))
              (pure (Sail.BitVec.updateSubrange __tmp 18 18 (Sail.BitVec.extractLsb split_vec 0 0))) ) : SailM (BitVec 32) )
            (EDSCR_write __tmp))
        else
          (do
            (EDSCR_write
              (_update_EDSCR_Type_SDD (← (EDSCR_read ()))
                (← (do
                  if ((← (ExternalSecureInvasiveDebugEnabled ())) : Bool)
                  then (pure 0#1)
                  else (pure 1#1)))))
            (EDSCR_write (_update_EDSCR_Type_NS (← (EDSCR_read ())) (← (__UNKNOWN_bit ()))))) ) : SailM Unit )
      (EDSCR_write (_update_EDSCR_Type_RW (← (EDSCR_read ())) 0b1111#4)))
  else
    (do
      (EDSCR_write (_update_EDSCR_Type_EL (← (EDSCR_read ())) (← readReg PSTATE).EL))
      let ss ← (( do (CurrentSecurityState ()) ) : SailM SecurityState )
      let _ ← (( do
        if ((← (HaveRME ())) : Bool)
        then
          (do
            match ss with
            | .SS_Secure =>
              (do
                let __tmp ← (( do (EDSCR_read ()) ) : SailM EDSCR_Type )
                let __tmp : (BitVec 32) :=
                  let __tmp : (BitVec 32) := (Sail.BitVec.updateSubrange __tmp 15 15 (Sail.BitVec.extractLsb 0b00#2 1 1))
                  (Sail.BitVec.updateSubrange __tmp 18 18 (Sail.BitVec.extractLsb 0b00#2 0 0))
                (EDSCR_write __tmp))
            | .SS_NonSecure =>
              (do
                let __tmp ← (( do (EDSCR_read ()) ) : SailM EDSCR_Type )
                let __tmp : (BitVec 32) :=
                  let __tmp : (BitVec 32) := (Sail.BitVec.updateSubrange __tmp 15 15 (Sail.BitVec.extractLsb 0b01#2 1 1))
                  (Sail.BitVec.updateSubrange __tmp 18 18 (Sail.BitVec.extractLsb 0b01#2 0 0))
                (EDSCR_write __tmp))
            | .SS_Root =>
              (do
                let __tmp ← (( do (EDSCR_read ()) ) : SailM EDSCR_Type )
                let __tmp : (BitVec 32) :=
                  let __tmp : (BitVec 32) := (Sail.BitVec.updateSubrange __tmp 15 15 (Sail.BitVec.extractLsb 0b10#2 1 1))
                  (Sail.BitVec.updateSubrange __tmp 18 18 (Sail.BitVec.extractLsb 0b10#2 0 0))
                (EDSCR_write __tmp))
            | .SS_Realm =>
              (do
                let __tmp ← (( do (EDSCR_read ()) ) : SailM EDSCR_Type )
                let __tmp : (BitVec 32) :=
                  let __tmp : (BitVec 32) := (Sail.BitVec.updateSubrange __tmp 15 15 (Sail.BitVec.extractLsb 0b11#2 1 1))
                  (Sail.BitVec.updateSubrange __tmp 18 18 (Sail.BitVec.extractLsb 0b11#2 0 0))
                (EDSCR_write __tmp)))
        else
          (EDSCR_write
            (_update_EDSCR_Type_NS (← (EDSCR_read ()))
              (if ((BEq.beq ss SS_Secure) : Bool)
              then 0#1
              else 1#1))) ) : SailM Unit )
      let RW ← (( do (undefined_bitvector 4) ) : SailM (BitVec 4) )
      let RW ← do
        (pure (BitVec.update RW 1
            (Bit
              (← (do
                if ((← (ELUsingAArch32 EL1)) : Bool)
                then (pure 0#1)
                else (pure 1#1))))))
      let RW ← (( do
        if (((← readReg PSTATE).EL != EL0) : Bool)
        then (pure (BitVec.update RW 0 (Bit (BitVec.join1 [(BitVec.access RW 1)]))))
        else
          (do
            (pure (BitVec.update RW 0
                (Bit
                  (← (do
                    if ((← (UsingAArch32 ())) : Bool)
                    then (pure 0#1)
                    else (pure 1#1))))))) ) : SailM (BitVec 4) )
      let RW ← (( do
        if ((←((pure (! (HaveEL EL2))) <||> (do
             (((pure (HaveEL EL3)) <&&> (do
               (pure ((_get_SCRType_NS (← (SCR_GEN_read ()))) == 0#1)))) <&&> (do
               (pure (! (← (IsSecureEL2Enabled ()))))))))) : Bool)
        then (pure (BitVec.update RW 2 (Bit (BitVec.join1 [(BitVec.access RW 1)]))))
        else
          (do
            (pure (BitVec.update RW 2
                (Bit
                  (← (do
                    if ((← (ELUsingAArch32 EL2)) : Bool)
                    then (pure 0#1)
                    else (pure 1#1))))))) ) : SailM (BitVec 4) )
      let RW ← (( do
        if ((! (HaveEL EL3)) : Bool)
        then (pure (BitVec.update RW 3 (Bit (BitVec.join1 [(BitVec.access RW 2)]))))
        else
          (do
            (pure (BitVec.update RW 3
                (Bit
                  (← (do
                    if ((← (ELUsingAArch32 EL3)) : Bool)
                    then (pure 0#1)
                    else (pure 1#1))))))) ) : SailM (BitVec 4) )
      let RW ← (( do
        if (((BitVec.join1 [(BitVec.access RW 3)]) == 0#1) : Bool)
        then (do (pure (Sail.BitVec.updateSubrange RW 2 0 (← (__UNKNOWN_bits 3)))))
        else
        (do
        if (((BitVec.join1 [(BitVec.access RW 2)]) == 0#1) : Bool)
        then (do (pure (Sail.BitVec.updateSubrange RW 1 0 (← (__UNKNOWN_bits 2)))))
        else
        (do
        if (((BitVec.join1 [(BitVec.access RW 1)]) == 0#1) : Bool)
        then (do (pure (BitVec.update RW 0 (Bit (← (__UNKNOWN_bit ()))))))
        else (pure RW))) ) : SailM (BitVec 4) )
      (EDSCR_write (_update_EDSCR_Type_RW (← (EDSCR_read ())) RW)))

def CTI_SignalEvent (id : CrossTriggerIn) : Unit :=
  ()

def StopInstructionPrefetchAndEnableITR (_ : Unit) : Unit :=
  ()

/-- Type quantifiers: k_is_async : Bool -/
def Halt__1 (reason : (BitVec 6)) (is_async : Bool) : SailM Unit := do
  let _ ← (( do
    if ((←((HaveTME ()) <&&> (do
         (pure ((← readReg TSTATE).depth >b 0))))) : Bool)
    then (FailTransaction TMFailure_DBG false)
    else (pure ()) ) : SailM Unit )
  let _ : Unit := (CTI_SignalEvent CrossTriggerIn_CrossHalt)
  let preferred_restart_address ← (( do (ThisInstrAddr 64) ) : SailM (BitVec 64) )
  let spsr ← (( do (GetPSRFromPSTATE DebugState 64) ) : SailM (BitVec 64) )
  let spsr ← (( do
    if ((←((pure (((← (HaveBTIExt ())) && (! is_async)) && (! ((reason == DebugHalt_Step_Normal) || ((reason == DebugHalt_Step_Exclusive) || ((reason == DebugHalt_Step_NoSyndrome) || ((reason == DebugHalt_Breakpoint) || (reason == DebugHalt_HaltInstruction)))))))) <&&> (do
         (ConstrainUnpredictableBool Unpredictable_ZEROBTYPE)))) : Bool)
    then (pure (Sail.BitVec.updateSubrange spsr 11 10 0b00#2))
    else (pure spsr) ) : SailM (BitVec 64) )
  let _ ← (( do
    if ((← (UsingAArch32 ())) : Bool)
    then
      (do
        (DLR_write (Sail.BitVec.extractLsb preferred_restart_address 31 0))
        (DSPSR_write (Mk_DSPSR_Type (Sail.BitVec.extractLsb spsr 31 0)))
        if ((← (Havev8p9Debug ())) : Bool)
        then (DSPSR2_write (Mk_DSPSR2_Type (Sail.BitVec.extractLsb spsr 63 32)))
        else (pure ()))
    else
      (do
        writeReg DLR_EL0 preferred_restart_address
        writeReg DSPSR_EL0 (Mk_DSPSR_EL0_Type spsr)) ) : SailM Unit )
  (EDSCR_write (_update_EDSCR_Type_ITE (← (EDSCR_read ())) 1#1))
  (EDSCR_write (_update_EDSCR_Type_ITO (← (EDSCR_read ())) 0#1))
  let _ ← (( do
    if ((← (HaveRME ())) : Bool)
    then
      (do
        if (((← readReg PSTATE).EL == EL3) : Bool)
        then (EDSCR_write (_update_EDSCR_Type_SDD (← (EDSCR_read ())) 0#1))
        else
          (EDSCR_write
            (_update_EDSCR_Type_SDD (← (EDSCR_read ()))
              (← (do
                if ((← (ExternalRootInvasiveDebugEnabled ())) : Bool)
                then (pure 0#1)
                else (pure 1#1))))))
    else
    (do
    if ((BEq.beq (← (CurrentSecurityState ())) SS_Secure) : Bool)
    then (EDSCR_write (_update_EDSCR_Type_SDD (← (EDSCR_read ())) 0#1))
    else
    (do
    if ((HaveEL EL3) : Bool)
    then
      (EDSCR_write
        (_update_EDSCR_Type_SDD (← (EDSCR_read ()))
          (← (do
            if ((← (ExternalSecureInvasiveDebugEnabled ())) : Bool)
            then (pure 0#1)
            else (pure 1#1)))))
    else (EDSCR_write (_update_EDSCR_Type_SDD (← (EDSCR_read ())) 1#1)))) ) : SailM Unit )
  (EDSCR_write (_update_EDSCR_Type_MA (← (EDSCR_read ())) 0#1))
  let _ ← (( do
    if ((← (UsingAArch32 ())) : Bool)
    then
      (do
        let split_vec ← do (__UNKNOWN_bits 14)
        writeReg PSTATE { (← readReg PSTATE) with IT := (Sail.BitVec.extractLsb split_vec 13 6) }
        writeReg PSTATE { (← readReg PSTATE) with SS := (Sail.BitVec.extractLsb split_vec 5 5) }
        writeReg PSTATE { (← readReg PSTATE) with SSBS := (Sail.BitVec.extractLsb split_vec 4 4) }
        writeReg PSTATE { (← readReg PSTATE) with A := (Sail.BitVec.extractLsb split_vec 3 3) }
        writeReg PSTATE { (← readReg PSTATE) with I := (Sail.BitVec.extractLsb split_vec 2 2) }
        writeReg PSTATE { (← readReg PSTATE) with F := (Sail.BitVec.extractLsb split_vec 1 1) }
        writeReg PSTATE { (← readReg PSTATE) with T := (Sail.BitVec.extractLsb split_vec 0 0) })
    else
      (do
        let split_vec ← do (__UNKNOWN_bits 6)
        writeReg PSTATE { (← readReg PSTATE) with SS := (Sail.BitVec.extractLsb split_vec 5 5) }
        writeReg PSTATE { (← readReg PSTATE) with SSBS := (Sail.BitVec.extractLsb split_vec 4 4) }
        writeReg PSTATE { (← readReg PSTATE) with D := (Sail.BitVec.extractLsb split_vec 3 3) }
        writeReg PSTATE { (← readReg PSTATE) with A := (Sail.BitVec.extractLsb split_vec 2 2) }
        writeReg PSTATE { (← readReg PSTATE) with I := (Sail.BitVec.extractLsb split_vec 1 1) }
        writeReg PSTATE { (← readReg PSTATE) with F := (Sail.BitVec.extractLsb split_vec 0 0) }
        writeReg PSTATE { (← readReg PSTATE) with TCO := 1#1 }
        writeReg PSTATE { (← readReg PSTATE) with BTYPE := 0b00#2 }) ) : SailM Unit )
  writeReg PSTATE { (← readReg PSTATE) with IL := 0#1 }
  let _ : Unit := (StopInstructionPrefetchAndEnableITR ())
  (EDSCR_write (_update_EDSCR_Type_STATUS (← (EDSCR_read ())) reason))
  (UpdateEDSCRFields ())
  if ((! is_async) : Bool)
  then (EndOfInstruction ())
  else (pure ())

def Halt (reason : (BitVec 6)) : SailM Unit := do
  let is_async : Bool := false
  (Halt__1 reason is_async)

def undefined_DBGOSDLR_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def _get_DBGOSDLR_Type_DLK (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _get_OSDLR_EL1_Type_DLK (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def undefined_OSDLR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def DBGOSDLR_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _DBGOSDLR ) : SailM DBGOSDLR_Type )
  (pure (Sail.BitVec.updateSubrange r 31 0 (BitVec.slice (← readReg OSDLR_EL1) 0 32)))

def undefined_DBGPRCR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_DBGPRCR_EL1_Type_CORENPDRQ (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _get_DBGPRCR_Type_CORENPDRQ (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def undefined_DBGPRCR_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def DBGPRCR_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _DBGPRCR ) : SailM DBGPRCR_Type )
  (pure (Sail.BitVec.updateSubrange r 31 0 (BitVec.slice (← readReg DBGPRCR_EL1) 0 32)))

def HaveDoubleLock (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_DoubleLock)

def DoubleLockStatus (_ : Unit) : SailM Bool := do
  if ((! (← (HaveDoubleLock ()))) : Bool)
  then (pure false)
  else
  (do
  if ((← (ELUsingAArch32 EL1)) : Bool)
  then (((pure ((_get_DBGOSDLR_Type_DLK (← (DBGOSDLR_read ()))) == 1#1)) <&&> (do (pure ((_get_DBGPRCR_Type_CORENPDRQ (← (DBGPRCR_read ()))) == 0#1)))) <&&> (do (pure (! (← (Halted ()))))))
  else (((pure ((_get_OSDLR_EL1_Type_DLK (← readReg OSDLR_EL1)) == 1#1)) <&&> (do (pure ((_get_DBGPRCR_EL1_Type_CORENPDRQ (← readReg DBGPRCR_EL1)) == 0#1)))) <&&> (do (pure (! (← (Halted ())))))))

def HaltingAllowed (_ : Unit) : SailM Bool := do
  if ((←((Halted ()) <||> (do
       (DoubleLockStatus ())))) : Bool)
  then (pure false)
  else
    (do
      let ss ← (( do (CurrentSecurityState ()) ) : SailM SecurityState )
      match ss with
      | .SS_NonSecure => (ExternalInvasiveDebugEnabled ())
      | .SS_Secure => (ExternalSecureInvasiveDebugEnabled ())
      | .SS_Root => (ExternalRootInvasiveDebugEnabled ())
      | .SS_Realm => (ExternalRealmInvasiveDebugEnabled ()))

/-- Type quantifiers: k_round : Bool, shift : Int, value_name : Int -/
def RShr (value_name : Int) (shift : Int) (round : Bool) : SailM Int := do
  sail_assert (shift >b 0) "src/v8_base.sail:8066.20-8066.21"
  if (round : Bool)
  then (pure (Int.shiftr (value_name +i (Int.shiftl 1 (shift -i 1))) shift))
  else (pure (Int.shiftr value_name shift))

def EffectiveSCR_EL3_NSE (_ : Unit) : SailM (BitVec 1) := do
  if ((! (← (HaveRME ()))) : Bool)
  then (pure 0#1)
  else (pure (_get_SCR_EL3_Type_NSE (← readReg SCR_EL3)))

def ELFromM32 (mode : (BitVec 5)) : SailM (Bool × (BitVec 2)) := do
  let el ← (( do (undefined_bitvector 2) ) : SailM (BitVec 2) )
  let valid_name ← (( do (pure (! (← (BadMode mode)))) ) : SailM Bool )
  let effective_nse_ns ← (( do (pure ((← (EffectiveSCR_EL3_NSE ())) +++ (← (EffectiveSCR_EL3_NS ())))) ) : SailM (BitVec 2) )
  let (el, valid_name) ← (( do
    let questionMark := mode
    let (el, valid_name) ← (( do
      if ((questionMark == M32_Monitor) : Bool)
      then
        (let el : (BitVec 2) := EL3
        (pure (el, valid_name)))
      else
        (do
          let (el, valid_name) ← (( do
            if ((questionMark == M32_Hyp) : Bool)
            then
              (let el : (BitVec 2) := EL2
              (pure (el, valid_name)))
            else
              (do
                let (el, valid_name) ← (( do
                  if ((questionMark == M32_FIQ) : Bool)
                  then
                    (do
                      let el ← do
                        if ((←(((pure (HaveEL EL3)) <&&> (do
                             (pure (! (← (HaveAArch64 ())))))) <&&> (do
                             (pure ((_get_SCR_Type_NS (← readReg SCR)) == 0#1))))) : Bool)
                        then (pure EL3)
                        else (pure EL1)
                      (pure (el, valid_name)))
                  else
                    (do
                      let (el, valid_name) ← (( do
                        if ((questionMark == M32_IRQ) : Bool)
                        then
                          (do
                            let el ← do
                              if ((←(((pure (HaveEL EL3)) <&&> (do
                                   (pure (! (← (HaveAArch64 ())))))) <&&> (do
                                   (pure ((_get_SCR_Type_NS (← readReg SCR)) == 0#1))))) : Bool)
                              then (pure EL3)
                              else (pure EL1)
                            (pure (el, valid_name)))
                        else
                          (do
                            let (el, valid_name) ← (( do
                              if ((questionMark == M32_Svc) : Bool)
                              then
                                (do
                                  let el ← do
                                    if ((←(((pure (HaveEL EL3)) <&&> (do
                                         (pure (! (← (HaveAArch64 ())))))) <&&> (do
                                         (pure ((_get_SCR_Type_NS (← readReg SCR)) == 0#1))))) : Bool)
                                    then (pure EL3)
                                    else (pure EL1)
                                  (pure (el, valid_name)))
                              else
                                (do
                                  let (el, valid_name) ← (( do
                                    if ((questionMark == M32_Abort) : Bool)
                                    then
                                      (do
                                        let el ← do
                                          if ((←(((pure (HaveEL EL3)) <&&> (do
                                               (pure (! (← (HaveAArch64 ())))))) <&&> (do
                                               (pure ((_get_SCR_Type_NS (← readReg SCR)) == 0#1))))) : Bool)
                                          then (pure EL3)
                                          else (pure EL1)
                                        (pure (el, valid_name)))
                                    else
                                      (do
                                        let (el, valid_name) ← (( do
                                          if ((questionMark == M32_Undef) : Bool)
                                          then
                                            (do
                                              let el ← do
                                                if ((←(((pure (HaveEL EL3)) <&&> (do
                                                     (pure (! (← (HaveAArch64 ())))))) <&&> (do
                                                     (pure ((_get_SCR_Type_NS (← readReg SCR)) == 0#1))))) : Bool)
                                                then (pure EL3)
                                                else (pure EL1)
                                              (pure (el, valid_name)))
                                          else
                                            (do
                                              let (el, valid_name) ← (( do
                                                if ((questionMark == M32_System) : Bool)
                                                then
                                                  (do
                                                    let el ← do
                                                      if ((←(((pure (HaveEL EL3)) <&&> (do
                                                           (pure (! (← (HaveAArch64 ())))))) <&&> (do
                                                           (pure ((_get_SCR_Type_NS (← readReg SCR)) == 0#1))))) : Bool)
                                                      then (pure EL3)
                                                      else (pure EL1)
                                                    (pure (el, valid_name)))
                                                else
                                                  (let (el, valid_name) : ((BitVec 2) × Bool) :=
                                                    if ((questionMark == M32_User) : Bool)
                                                    then
                                                      (let el : (BitVec 2) := EL0
                                                      (el, valid_name))
                                                    else
                                                      (let valid_name : Bool := false
                                                      (el, valid_name))
                                                  (pure (el, valid_name))) ) : SailM ((BitVec 2) × Bool) )
                                              (pure (el, valid_name))) ) : SailM ((BitVec 2) × Bool) )
                                        (pure (el, valid_name))) ) : SailM ((BitVec 2) × Bool) )
                                  (pure (el, valid_name))) ) : SailM ((BitVec 2) × Bool) )
                            (pure (el, valid_name))) ) : SailM ((BitVec 2) × Bool) )
                      (pure (el, valid_name))) ) : SailM ((BitVec 2) × Bool) )
                (pure (el, valid_name))) ) : SailM ((BitVec 2) × Bool) )
          (pure (el, valid_name))) ) : SailM ((BitVec 2) × Bool) )
    (pure (el, valid_name)) ) : SailM ((BitVec 2) × Bool) )
  let valid_name ← (( do
    if ((←((pure ((valid_name && (el == EL2)) && (HaveEL EL3))) <&&> (do
         (pure ((_get_SCRType_NS (← (SCR_GEN_read ()))) == 0#1))))) : Bool)
    then (pure false)
    else
    (do
    if (((←((pure valid_name) <&&> (do
           (HaveRME ())))) && (effective_nse_ns == 0b10#2)) : Bool)
    then (pure false)
    else (pure valid_name)) ) : SailM Bool )
  let el ← (( do
    if ((! valid_name) : Bool)
    then (do (__UNKNOWN_bits 2))
    else (pure el) ) : SailM (BitVec 2) )
  let el := el
  (pure (valid_name, el))

def undefined_GCSCR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_GCSCR_EL1_Type_EXLOCKEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)

def _get_GCSCR_EL2_Type_EXLOCKEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)

def _get_GCSCR_EL3_Type_EXLOCKEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)

def undefined_GCSCR_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_GCSCR_EL3_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def GetCurrentEXLOCKEN (_ : Unit) : SailM Bool := do
  let questionMark ← do (pure (← readReg PSTATE).EL)
  if ((questionMark == EL0) : Bool)
  then
    (do
      (Unreachable ())
      (undefined_bool ()))
  else
  (do
  if ((questionMark == EL1) : Bool)
  then (pure ((_get_GCSCR_EL1_Type_EXLOCKEN (← readReg GCSCR_EL1)) == 1#1))
  else
  (do
  if ((questionMark == EL2) : Bool)
  then (pure ((_get_GCSCR_EL2_Type_EXLOCKEN (← readReg GCSCR_EL2)) == 1#1))
  else
  (do
  if ((questionMark == EL3) : Bool)
  then (pure ((_get_GCSCR_EL3_Type_EXLOCKEN (← readReg GCSCR_EL3)) == 1#1))
  else (do (undefined_bool ())))))

def AArch32_WriteMode (mode : (BitVec 5)) : SailM Unit := do
  let el ← (( do (undefined_bitvector 2) ) : SailM (BitVec 2) )
  let valid_name ← (( do (undefined_bool ()) ) : SailM Bool )
  let (el, valid_name) ← (( do
    let (tup__0, tup__1) ← do (ELFromM32 mode)
    let valid_name : Bool := tup__0
    let el : (BitVec 2) := tup__1
    (pure (el, valid_name)) ) : SailM ((BitVec 2) × Bool) )
  sail_assert valid_name "src/v8_base.sail:8277.21-8277.22"
  writeReg PSTATE { (← readReg PSTATE) with M := mode }
  writeReg PSTATE { (← readReg PSTATE) with EL := el }
  writeReg PSTATE { (← readReg PSTATE) with nRW := 1#1 }
  writeReg PSTATE { (← readReg PSTATE) with SP := 
    if (((mode == M32_User) || (mode == M32_System)) : Bool)
    then 0#1
    else 1#1 }

def undefined_HCR_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def HCR_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _HCR ) : SailM HCR_Type )
  (pure (Sail.BitVec.updateSubrange r 31 0 (BitVec.slice (← readReg HCR_EL2) 0 32)))

def undefined_HSCTLR_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def _get_HSCTLR_Type_EE (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 25 25)

def _get_SCTLR_Type_EE (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 25 25)

def _get_HSCTLR_Type_TE (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 30 30)

def _get_SCTLR_Type_TE (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 30 30)

def undefined_SCTLR_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def HSCTLR_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _HSCTLR ) : SailM HSCTLR_Type )
  (pure (Sail.BitVec.updateSubrange r 31 0 (BitVec.slice (← readReg SCTLR_EL2) 0 32)))

def undefined_SCTLR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_SCTLR_EL3_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_SCTLR_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def _get_SCTLR_Type_V (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 13 13)

def SCTLR_NS_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _SCTLR_NS ) : SailM SCTLR_Type )
  (pure (Sail.BitVec.updateSubrange r 31 0 (BitVec.slice (← readReg SCTLR_EL1) 0 32)))

def SCTLR_read__2 (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do (undefined_SCTLR_Type ()) ) : SailM SCTLR_Type )
  if ((←((ELUsingAArch32 EL3) <&&> (do
       (pure (BEq.beq (← (CurrentSecurityState ())) SS_Secure))))) : Bool)
  then
    (do
      let r ← do readReg SCTLR_S
      let r : SCTLR_Type := (BitVec.update r 11 (Bit 1#1))
      (pure (BitVec.update r 22 (Bit 1#1))))
  else
    (do
      let r ← do (SCTLR_NS_read ())
      let r : SCTLR_Type := (BitVec.update r 11 (Bit 1#1))
      (pure (BitVec.update r 22 (Bit 1#1))))

def SCTLR_read (regime : (BitVec 2)) : SailM (BitVec 64) := do
  let r ← (( do (undefined_bitvector 64) ) : SailM (BitVec 64) )
  let r ← (( do
    let questionMark := regime
    if ((questionMark == EL1) : Bool)
    then (do readReg SCTLR_EL1)
    else
    (do
    if ((questionMark == EL2) : Bool)
    then (do readReg SCTLR_EL2)
    else
    (do
    if ((questionMark == EL3) : Bool)
    then (do readReg SCTLR_EL3)
    else
      (do
        (Unreachable ())
        (pure r)))) ) : SailM (BitVec 64) )
  (pure (Mk_SCTLRType r))

def SCTLR_read__1 (_ : Unit) : SailM (BitVec 64) := do
  (SCTLR_read (← (S1TranslationRegime__1 ())))

def ConditionHolds (cond : (BitVec 4)) : SailM Bool := do
  let result ← (( do (undefined_bool ()) ) : SailM Bool )
  let result ← (( do
    match ((Sail.BitVec.extractLsb cond 3 1) : BitVec 3) with
    | 0b000 => (do (pure ((← readReg PSTATE).Z == 1#1)))
    | 0b001 => (do (pure ((← readReg PSTATE).C == 1#1)))
    | 0b010 => (do (pure ((← readReg PSTATE).N == 1#1)))
    | 0b011 => (do (pure ((← readReg PSTATE).V == 1#1)))
    | 0b100 => (do ((pure ((← readReg PSTATE).C == 1#1)) <&&> (do (pure ((← readReg PSTATE).Z == 0#1)))))
    | 0b101 => (do (pure ((← readReg PSTATE).N == (← readReg PSTATE).V)))
    | 0b110 => (do ((pure ((← readReg PSTATE).N == (← readReg PSTATE).V)) <&&> (do (pure ((← readReg PSTATE).Z == 0#1)))))
    | _ => (pure true) ) : SailM Bool )
  if ((((BitVec.join1 [(BitVec.access cond 0)]) == 1#1) && (cond != 0b1111#4)) : Bool)
  then (pure (! result))
  else (pure result)

def AArch64_MaybeZeroRegisterUppers (_ : Unit) : SailM Unit := do
  sail_assert (← (UsingAArch32 ())) "src/v8_base.sail:8991.25-8991.26"
  let first : Nat := 0
  let last : Nat := 14
  let include_R15_name ← (( do (undefined_bool ()) ) : SailM Bool )
  let (first, include_R15_name, last) ← (( do
    if ((←((pure ((← readReg PSTATE).EL == EL0)) <&&> (do
         (pure (! (← (ELUsingAArch32 EL1))))))) : Bool)
    then
      (let first : Nat := 0
      let last : Nat := 14
      let include_R15_name : Bool := false
      (pure (first, include_R15_name, last)))
    else
      (do
        let (first, include_R15_name, last) ← (( do
          if ((←((((pure ((← readReg PSTATE).EL == EL0)) <||> (do
               (pure ((← readReg PSTATE).EL == EL1)))) <&&> (do
               (EL2Enabled ()))) <&&> (do
               (pure (! (← (ELUsingAArch32 EL2))))))) : Bool)
          then
            (let first : Nat := 0
            let last : Nat := 30
            let include_R15_name : Bool := false
            (pure (first, include_R15_name, last)))
          else
            (let first : Nat := 0
            let last : Nat := 30
            let include_R15_name : Bool := true
            (pure (first, include_R15_name, last))) ) : SailM (Int × Bool × Int) )
        (pure (first, include_R15_name, last))) ) : SailM (Int × Bool × Int) )
  let last := last
  let first := first
  let loop_n_lower := first
  let loop_n_upper := last
  let mut loop_vars := ()
  for n in [loop_n_lower:loop_n_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      if ((←((pure ((n != 15) || include_R15_name)) <&&> (do
           (ConstrainUnpredictableBool Unpredictable_ZEROUPPER)))) : Bool)
      then (set_R_bits n 63 32 (Zeros (n := 32)))
      else (pure ())
  (pure loop_vars)

def ThisInstrLength (_ : Unit) : SailM Int := do
  if ((BEq.beq (← readReg __ThisInstrEnc) __T16) : Bool)
  then (pure 16)
  else (pure 32)

def AArch64_ExceptionClass (exceptype : Exception) (target_el : (BitVec 2)) : SailM (Int × (BitVec 1)) := do
  let il_is_valid : Bool := true
  let from_32 ← (( do (UsingAArch32 ()) ) : SailM Bool )
  let ec ← (( do (undefined_int ()) ) : SailM Int )
  let (ec, il_is_valid) ← (( do
    match exceptype with
    | .Exception_Uncategorized =>
      (let ec : Int := (BitVec.toNat 0x00#8)
      let il_is_valid : Bool := false
      (pure (ec, il_is_valid)))
    | .Exception_WFxTrap =>
      (let ec : Int := (BitVec.toNat 0x01#8)
      (pure (ec, il_is_valid)))
    | .Exception_CP15RTTrap =>
      (do
        let ec : Int := (BitVec.toNat 0x03#8)
        sail_assert from_32 "src/v8_base.sail:9037.24-9037.25"
        (pure (ec, il_is_valid)))
    | .Exception_CP15RRTTrap =>
      (do
        let ec : Int := (BitVec.toNat 0x04#8)
        sail_assert from_32 "src/v8_base.sail:9041.24-9041.25"
        (pure (ec, il_is_valid)))
    | .Exception_CP14RTTrap =>
      (do
        let ec : Int := (BitVec.toNat 0x05#8)
        sail_assert from_32 "src/v8_base.sail:9045.24-9045.25"
        (pure (ec, il_is_valid)))
    | .Exception_CP14DTTrap =>
      (do
        let ec : Int := (BitVec.toNat 0x06#8)
        sail_assert from_32 "src/v8_base.sail:9049.24-9049.25"
        (pure (ec, il_is_valid)))
    | .Exception_AdvSIMDFPAccessTrap =>
      (let ec : Int := (BitVec.toNat 0x07#8)
      (pure (ec, il_is_valid)))
    | .Exception_FPIDTrap =>
      (let ec : Int := (BitVec.toNat 0x08#8)
      (pure (ec, il_is_valid)))
    | .Exception_PACTrap =>
      (let ec : Int := (BitVec.toNat 0x09#8)
      (pure (ec, il_is_valid)))
    | .Exception_LDST64BTrap =>
      (let ec : Int := (BitVec.toNat 0x0A#8)
      (pure (ec, il_is_valid)))
    | .Exception_TSTARTAccessTrap =>
      (let ec : Int := (BitVec.toNat 0x1B#8)
      (pure (ec, il_is_valid)))
    | .Exception_GPC =>
      (let ec : Int := (BitVec.toNat 0x1E#8)
      (pure (ec, il_is_valid)))
    | .Exception_CP14RRTTrap =>
      (do
        let ec : Int := (BitVec.toNat 0x0C#8)
        sail_assert from_32 "src/v8_base.sail:9071.24-9071.25"
        (pure (ec, il_is_valid)))
    | .Exception_BranchTarget =>
      (let ec : Int := (BitVec.toNat 0x0D#8)
      (pure (ec, il_is_valid)))
    | .Exception_IllegalState =>
      (let ec : Int := (BitVec.toNat 0x0E#8)
      let il_is_valid : Bool := false
      (pure (ec, il_is_valid)))
    | .Exception_SupervisorCall =>
      (let ec : Int := (BitVec.toNat 0x11#8)
      (pure (ec, il_is_valid)))
    | .Exception_HypervisorCall =>
      (let ec : Int := (BitVec.toNat 0x12#8)
      (pure (ec, il_is_valid)))
    | .Exception_MonitorCall =>
      (let ec : Int := (BitVec.toNat 0x13#8)
      (pure (ec, il_is_valid)))
    | .Exception_SystemRegisterTrap =>
      (do
        let ec : Int := (BitVec.toNat 0x18#8)
        sail_assert (! from_32) "src/v8_base.sail:9091.34-9091.35"
        (pure (ec, il_is_valid)))
    | .Exception_SystemRegister128Trap =>
      (do
        let ec : Int := (BitVec.toNat 0x14#8)
        sail_assert (! from_32) "src/v8_base.sail:9095.34-9095.35"
        (pure (ec, il_is_valid)))
    | .Exception_SVEAccessTrap =>
      (do
        let ec : Int := (BitVec.toNat 0x19#8)
        sail_assert (! from_32) "src/v8_base.sail:9099.34-9099.35"
        (pure (ec, il_is_valid)))
    | .Exception_ERetTrap =>
      (do
        let ec : Int := (BitVec.toNat 0x1A#8)
        sail_assert (! from_32) "src/v8_base.sail:9103.34-9103.35"
        (pure (ec, il_is_valid)))
    | .Exception_PACFail =>
      (do
        let ec : Int := (BitVec.toNat 0x1C#8)
        sail_assert (! from_32) "src/v8_base.sail:9107.34-9107.35"
        (pure (ec, il_is_valid)))
    | .Exception_SMEAccessTrap =>
      (do
        let ec : Int := (BitVec.toNat 0x1D#8)
        sail_assert (! from_32) "src/v8_base.sail:9111.34-9111.35"
        (pure (ec, il_is_valid)))
    | .Exception_InstructionAbort =>
      (let ec : Int := (BitVec.toNat 0x20#8)
      let il_is_valid : Bool := false
      (pure (ec, il_is_valid)))
    | .Exception_PCAlignment =>
      (let ec : Int := (BitVec.toNat 0x22#8)
      let il_is_valid : Bool := false
      (pure (ec, il_is_valid)))
    | .Exception_DataAbort =>
      (let ec : Int := (BitVec.toNat 0x24#8)
      (pure (ec, il_is_valid)))
    | .Exception_NV2DataAbort =>
      (let ec : Int := (BitVec.toNat 0x25#8)
      (pure (ec, il_is_valid)))
    | .Exception_SPAlignment =>
      (do
        let ec : Int := (BitVec.toNat 0x26#8)
        let il_is_valid : Bool := false
        sail_assert (! from_32) "src/v8_base.sail:9130.34-9130.35"
        (pure (ec, il_is_valid)))
    | .Exception_MemCpyMemSet =>
      (let ec : Int := (BitVec.toNat 0x27#8)
      (pure (ec, il_is_valid)))
    | .Exception_GCSFail =>
      (do
        let ec : Int := (BitVec.toNat 0x2D#8)
        sail_assert (! from_32) "src/v8_base.sail:9137.34-9137.35"
        (pure (ec, il_is_valid)))
    | .Exception_FPTrappedException =>
      (let ec : Int := (BitVec.toNat 0x28#8)
      (pure (ec, il_is_valid)))
    | .Exception_SError =>
      (let ec : Int := (BitVec.toNat 0x2F#8)
      let il_is_valid : Bool := false
      (pure (ec, il_is_valid)))
    | .Exception_Breakpoint =>
      (let ec : Int := (BitVec.toNat 0x30#8)
      let il_is_valid : Bool := false
      (pure (ec, il_is_valid)))
    | .Exception_SoftwareStep =>
      (let ec : Int := (BitVec.toNat 0x32#8)
      let il_is_valid : Bool := false
      (pure (ec, il_is_valid)))
    | .Exception_Watchpoint =>
      (let ec : Int := (BitVec.toNat 0x34#8)
      let il_is_valid : Bool := false
      (pure (ec, il_is_valid)))
    | .Exception_NV2Watchpoint =>
      (let ec : Int := (BitVec.toNat 0x35#8)
      let il_is_valid : Bool := false
      (pure (ec, il_is_valid)))
    | .Exception_SoftwareBreakpoint =>
      (let ec : Int := (BitVec.toNat 0x38#8)
      (pure (ec, il_is_valid)))
    | .Exception_VectorCatch =>
      (do
        let ec : Int := (BitVec.toNat 0x3A#8)
        let il_is_valid : Bool := false
        sail_assert from_32 "src/v8_base.sail:9168.24-9168.25"
        (pure (ec, il_is_valid)))
    | _ =>
      (do
        (Unreachable ())
        (pure (ec, il_is_valid))) ) : SailM (Int × Bool) )
  let ec ← (( do
    if ((←((pure ((ec == (BitVec.toNat 0x20#8)) || (((ec == (BitVec.toNat 0x24#8)) || (((ec == (BitVec.toNat 0x30#8)) || (((ec == (BitVec.toNat 0x32#8)) || ((ec == (BitVec.toNat 0x34#8)) : Bool)) : Bool)) : Bool)) : Bool))) <&&> (do
         (pure (target_el == (← readReg PSTATE).EL))))) : Bool)
    then (pure (ec +i 1))
    else (pure ec) ) : SailM Int )
  let ec : Int :=
    if ((((ec == (BitVec.toNat 0x11#8)) || (((ec == (BitVec.toNat 0x12#8)) || (((ec == (BitVec.toNat 0x13#8)) || (((ec == (BitVec.toNat 0x28#8)) || ((ec == (BitVec.toNat 0x38#8)) : Bool)) : Bool)) : Bool)) : Bool)) && (! from_32)) : Bool)
    then (ec +i 4)
    else ec
  let ec := ec
  let il ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
  let il ← (( do
    if (il_is_valid : Bool)
    then
      (do
        if (((← (ThisInstrLength ())) == 32) : Bool)
        then (pure 1#1)
        else (pure 0#1))
    else (pure 1#1) ) : SailM (BitVec 1) )
  sail_assert (from_32 || (il == 1#1)) "src/v8_base.sail:9187.30-9187.31"
  (pure (ec, il))

def undefined_ESR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_ESR_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v

def undefined_ESR_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_ESR_EL2_Type (v : (BitVec 64)) : (BitVec 64) :=
  v

def undefined_ESR_EL3_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_ESR_EL3_Type (v : (BitVec 64)) : (BitVec 64) :=
  v

def ESR_set (regime : (BitVec 2)) (value_name : (BitVec 64)) : SailM Unit := do
  let r : (BitVec 64) := value_name
  let questionMark := regime
  if ((questionMark == EL1) : Bool)
  then writeReg ESR_EL1 (Mk_ESR_EL1_Type r)
  else
  (do
  if ((questionMark == EL2) : Bool)
  then writeReg ESR_EL2 (Mk_ESR_EL2_Type r)
  else
  (do
  if ((questionMark == EL3) : Bool)
  then writeReg ESR_EL3 (Mk_ESR_EL3_Type r)
  else (Unreachable ())))

def FAR_set (regime : (BitVec 2)) (value_name : (BitVec 64)) : SailM Unit := do
  let r : (BitVec 64) := value_name
  let questionMark := regime
  if ((questionMark == EL1) : Bool)
  then writeReg FAR_EL1 r
  else
  (do
  if ((questionMark == EL2) : Bool)
  then writeReg FAR_EL2 r
  else
  (do
  if ((questionMark == EL3) : Bool)
  then writeReg FAR_EL3 r
  else (Unreachable ())))

def undefined_HPFAR_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def HavePFAR (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_PFAR)

def undefined_MFAR_EL3_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_MFAR_EL3_Type (v : (BitVec 64)) : (BitVec 64) :=
  v

def undefined_PFAR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_PFAR_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v

def undefined_PFAR_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_PFAR_EL2_Type (v : (BitVec 64)) : (BitVec 64) :=
  v

def PFAR_set (regime : (BitVec 2)) (value_name : (BitVec 64)) : SailM Unit := do
  let r : (BitVec 64) := value_name
  sail_assert (←((HavePFAR ()) <||> (do
    (pure ((← (HaveRME ())) && (regime == EL3)))))) "src/v8_base.sail:9300.49-9300.50"
  let questionMark := regime
  if ((questionMark == EL1) : Bool)
  then writeReg PFAR_EL1 (Mk_PFAR_EL1_Type r)
  else
  (do
  if ((questionMark == EL2) : Bool)
  then writeReg PFAR_EL2 (Mk_PFAR_EL2_Type r)
  else
  (do
  if ((questionMark == EL3) : Bool)
  then writeReg MFAR_EL3 (Mk_MFAR_EL3_Type r)
  else (Unreachable ())))

def AArch64_ReportException (except : ExceptionRecord) (target_el : (BitVec 2)) : SailM Unit := do
  let ec ← (( do (undefined_int ()) ) : SailM Int )
  let il ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
  let exceptype : Exception := except.exceptype
  let (ec, il) ← (( do
    let (tup__0, tup__1) ← do (AArch64_ExceptionClass exceptype target_el)
    let ec : Int := tup__0
    let il : (BitVec 1) := tup__1
    (pure (ec, il)) ) : SailM (Int × (BitVec 1)) )
  let ec := ec
  let iss : (BitVec 25) := except.syndrome
  let iss2 : (BitVec 24) := except.syndrome2
  let il : (BitVec 1) :=
    if ((((ec == (BitVec.toNat 0x24#8)) || ((ec == (BitVec.toNat 0x25#8)) : Bool)) && ((BitVec.join1 [(BitVec.access iss 24)]) == 0#1)) : Bool)
    then 1#1
    else il
  let il := il
  (ESR_set target_el (Mk_ESRType (((((Zeros (n := 8)) +++ iss2) +++ (integer_subrange ec 5 0)) +++ il) +++ iss)))
  let _ ← (( do
    if (((BEq.beq exceptype Exception_InstructionAbort) || ((BEq.beq exceptype Exception_PCAlignment) || ((BEq.beq exceptype Exception_DataAbort) || ((BEq.beq exceptype Exception_NV2DataAbort) || ((BEq.beq exceptype Exception_NV2Watchpoint) || ((BEq.beq exceptype Exception_GPC) || (BEq.beq exceptype Exception_Watchpoint))))))) : Bool)
    then (FAR_set target_el except.vaddress)
    else (FAR_set target_el (← (__UNKNOWN_bits 64))) ) : SailM Unit )
  let _ ← (( do
    if (except.ipavalid : Bool)
    then
      (do
        writeReg HPFAR_EL2 (Sail.BitVec.updateSubrange (← readReg HPFAR_EL2) 47 4 (Sail.BitVec.extractLsb except.ipaddress 55 12))
        if ((←((IsSecureEL2Enabled ()) <&&> (do
             (pure (BEq.beq (← (CurrentSecurityState ())) SS_Secure))))) : Bool)
        then writeReg HPFAR_EL2 (Sail.BitVec.updateSubrange (← readReg HPFAR_EL2) 63 63 except.NS)
        else writeReg HPFAR_EL2 (Sail.BitVec.updateSubrange (← readReg HPFAR_EL2) 63 63 0#1))
    else
    (do
    if ((target_el == EL2) : Bool)
    then writeReg HPFAR_EL2 (Sail.BitVec.updateSubrange (← readReg HPFAR_EL2) 47 4 (← (__UNKNOWN_bits 44)))
    else (pure ())) ) : SailM Unit )
  if (except.pavalid : Bool)
  then
    (do
      let faultaddr : (BitVec 64) := (Sail.BitVec.zeroExtend except.paddress.address 64)
      let faultaddr ← (( do
        if ((← (HaveRME ())) : Bool)
        then
          (let faultaddr : (BitVec 64) :=
            match except.paddress.paspace with
            | .PAS_Secure => (Sail.BitVec.updateSubrange faultaddr 63 62 0b00#2)
            | .PAS_NonSecure => (Sail.BitVec.updateSubrange faultaddr 63 62 0b10#2)
            | .PAS_Root => (Sail.BitVec.updateSubrange faultaddr 63 62 0b01#2)
            | .PAS_Realm => (Sail.BitVec.updateSubrange faultaddr 63 62 0b11#2)
          if ((BEq.beq exceptype Exception_GPC) : Bool)
          then (pure (Sail.BitVec.updateSubrange faultaddr 11 0 (Zeros (n := 12))))
          else (pure faultaddr))
        else
          (pure (BitVec.update faultaddr 63
              (Bit
                (if ((BEq.beq except.paddress.paspace PAS_NonSecure) : Bool)
                then 1#1
                else 0#1)))) ) : SailM (BitVec 64) )
      (PFAR_set target_el faultaddr))
  else
  (do
  if ((←((HavePFAR ()) <||> (do
       (pure ((← (HaveRME ())) && (target_el == EL3)))))) : Bool)
  then (PFAR_set target_el (← (__UNKNOWN_bits 64)))
  else (pure ()))

def ELR_set (el : (BitVec 2)) (value_name : (BitVec 64)) : SailM Unit := do
  let r : (BitVec 64) := value_name
  let questionMark := el
  if ((questionMark == EL1) : Bool)
  then writeReg ELR_EL1 r
  else
  (do
  if ((questionMark == EL2) : Bool)
  then writeReg ELR_EL2 r
  else
  (do
  if ((questionMark == EL3) : Bool)
  then writeReg ELR_EL3 r
  else (Unreachable ())))

def ELR_set__1 (value_name : (BitVec 64)) : SailM Unit := do
  sail_assert ((← readReg PSTATE).EL != EL0) "src/v8_base.sail:9418.27-9418.28"
  (ELR_set (← readReg PSTATE).EL value_name)

def HaveDoubleFaultExt (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_DoubleFault)

def HaveIESB (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_IESB)

def MaybeZeroSVEUppers (target_el : (BitVec 2)) : SailM Unit := do
  let SVL ← do (CurrentSVL_read ())
  let VL ← do (CurrentVL_read ())
  let lower_enabled ← (( do (undefined_bool ()) ) : SailM Bool )
  if ((←((pure ((BitVec.toNat target_el) ≤b (BitVec.toNat (← readReg PSTATE).EL))) <||> (do
       (pure (! (← (IsSVEEnabled target_el))))))) : Bool)
  then (pure ())
  else
    (do
      let lower_enabled ← (( do
        if ((target_el == EL3) : Bool)
        then
          (do
            if ((← (EL2Enabled ())) : Bool)
            then (do (IsFPEnabled EL2))
            else (do (IsFPEnabled EL1)))
        else
        (do
        if ((target_el == EL2) : Bool)
        then
          (do
            sail_assert (! (← (ELUsingAArch32 EL2))) "src/v8_base.sail:9451.44-9451.45"
            if (((_get_HCR_EL2_Type_TGE (← readReg HCR_EL2)) == 0#1) : Bool)
            then (do (IsFPEnabled EL1))
            else (do (IsFPEnabled EL0)))
        else
          (do
            sail_assert (←((pure (target_el == EL1)) <&&> (do
              (pure (! (← (ELUsingAArch32 EL1))))))) "src/v8_base.sail:9458.63-9458.64"
            (IsFPEnabled EL0))) ) : SailM Bool )
      if (lower_enabled : Bool)
      then
        (do
          let VL ← do
            if ((← (IsSVEEnabled (← readReg PSTATE).EL)) : Bool)
            then (pure VL)
            else (pure 128)
          let PL := (Int.ediv VL 8)
          let loop_n_lower := 0
          let loop_n_upper := 31
          let mut loop_vars := ()
          for n in [loop_n_lower:loop_n_upper:1]i do
            let () := loop_vars
            loop_vars ← do
              if ((← (ConstrainUnpredictableBool Unpredictable_SVEZEROUPPER)) : Bool)
              then writeReg _Z (vectorUpdate (← readReg _Z) n (Sail.BitVec.zeroExtend (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg _Z) n) (VL -i 1) 0) MAX_VL))
              else (pure ())
          (pure loop_vars)
          let loop_n_lower := 0
          let loop_n_upper := 15
          let mut loop_vars_1 := ()
          for n in [loop_n_lower:loop_n_upper:1]i do
            let () := loop_vars_1
            loop_vars_1 ← do
              if ((← (ConstrainUnpredictableBool Unpredictable_SVEZEROUPPER)) : Bool)
              then writeReg _P (vectorUpdate (← readReg _P) n (Sail.BitVec.zeroExtend (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg _P) n) (PL -i 1) 0) MAX_PL))
              else (pure ())
          (pure loop_vars_1)
          let _ ← (( do
            if ((← (ConstrainUnpredictableBool Unpredictable_SVEZEROUPPER)) : Bool)
            then writeReg _FFR (Sail.BitVec.zeroExtend (Sail.BitVec.extractLsb (← readReg _FFR) (PL -i 1) 0) MAX_PL)
            else (pure ()) ) : SailM Unit )
          if ((←((HaveSME ()) <&&> (do
               (pure ((← readReg PSTATE).ZA == 1#1))))) : Bool)
          then
            (do
              let SVL := SVL
              let accessiblevecs := (Int.ediv SVL 8)
              let allvecs ← do (pure (fdiv_int (← (MaxImplementedSVL ())) 8))
              let loop_n_lower := 0
              let loop_n_upper := (accessiblevecs -i 1)
              let mut loop_vars_2 := ()
              for n in [loop_n_lower:loop_n_upper:1]i do
                let () := loop_vars_2
                loop_vars_2 ← do
                  if ((← (ConstrainUnpredictableBool Unpredictable_SMEZEROUPPER)) : Bool)
                  then writeReg _ZA (vectorUpdate (← readReg _ZA) n (Sail.BitVec.zeroExtend (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg _ZA) n) (SVL -i 1) 0) MAX_VL))
                  else (pure ())
              (pure loop_vars_2)
              let loop_n_lower := accessiblevecs
              let loop_n_upper := (allvecs -i 1)
              let mut loop_vars_3 := ()
              for n in [loop_n_lower:loop_n_upper:1]i do
                let () := loop_vars_3
                loop_vars_3 ← do
                  if ((← (ConstrainUnpredictableBool Unpredictable_SMEZEROUPPER)) : Bool)
                  then
                    (do
                      sail_assert ((0 ≤b n) && (n <b 256)) "src/v8_base.sail:9491.69-9491.70"
                      writeReg _ZA (vectorUpdate (← readReg _ZA) n (Zeros (n := MAX_VL))))
                  else (pure ())
              (pure loop_vars_3))
          else (pure ()))
      else (pure ()))

def ResetSVEState (_ : Unit) : SailM Unit := do
  let loop_n_lower := 0
  let loop_n_upper := 31
  let mut loop_vars := ()
  for n in [loop_n_lower:loop_n_upper:1]i do
    let () := loop_vars
    loop_vars ← do writeReg _Z (vectorUpdate (← readReg _Z) n (Zeros (n := MAX_VL)))
  (pure loop_vars)
  let loop_n_lower := 0
  let loop_n_upper := 15
  let mut loop_vars_1 := ()
  for n in [loop_n_lower:loop_n_upper:1]i do
    let () := loop_vars_1
    loop_vars_1 ← do writeReg _P (vectorUpdate (← readReg _P) n (Zeros (n := MAX_PL)))
  (pure loop_vars_1)
  writeReg _FFR (Zeros (n := MAX_PL))
  writeReg FPSR (Mk_FPSR_Type (Sail.BitVec.zeroExtend 0x0800009F#32 64))

def undefined_SPSR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_SPSR_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_SPSR_EL3_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_SPSR_abt_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_SPSR_fiq_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_SPSR_hyp_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def Mk_SPSR_hyp_Type (v : (BitVec 32)) : (BitVec 32) :=
  v

def SPSR_hyp_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _SPSR_hyp ) : SailM SPSR_hyp_Type )
  (pure (Sail.BitVec.updateSubrange r 31 0 (BitVec.slice (← readReg SPSR_EL2) 0 32)))

def SPSR_hyp_write (value_name : (BitVec 32)) : SailM Unit := do
  let r : SPSR_hyp_Type := value_name
  writeReg SPSR_EL2 (Sail.BitVec.updateSubrange (← readReg SPSR_EL2) 31 0 (BitVec.slice r 0 32))
  writeReg _SPSR_hyp r

def undefined_SPSR_irq_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_SPSR_mon_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def undefined_SPSR_svc_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def Mk_SPSR_svc_Type (v : (BitVec 32)) : (BitVec 32) :=
  v

def SPSR_svc_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _SPSR_svc ) : SailM SPSR_svc_Type )
  (pure (Sail.BitVec.updateSubrange r 31 0 (BitVec.slice (← readReg SPSR_EL1) 0 32)))

def SPSR_svc_write (value_name : (BitVec 32)) : SailM Unit := do
  let r : SPSR_svc_Type := value_name
  writeReg SPSR_EL1 (Sail.BitVec.updateSubrange (← readReg SPSR_EL1) 31 0 (BitVec.slice r 0 32))
  writeReg _SPSR_svc r

def undefined_SPSR_und_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

/-- Type quantifiers: N : Nat, N ≥ 0 -/
def SPSR_set {N : _} (value_name : (BitVec N)) : SailM Unit := do
  if ((← (UsingAArch32 ())) : Bool)
  then
    (do
      sail_assert (N == 32) "src/v8_base.sail:9811.22-9811.23"
      let questionMark ← do (pure (← readReg PSTATE).M)
      if ((questionMark == M32_FIQ) : Bool)
      then writeReg SPSR_fiq (Sail.BitVec.updateSubrange (← readReg SPSR_fiq) (N -i 1) 0 (Sail.BitVec.extractLsb value_name (N -i 1) 0))
      else
      (do
      if ((questionMark == M32_IRQ) : Bool)
      then writeReg SPSR_irq (Sail.BitVec.updateSubrange (← readReg SPSR_irq) (N -i 1) 0 (Sail.BitVec.extractLsb value_name (N -i 1) 0))
      else
      (do
      if ((questionMark == M32_Svc) : Bool)
      then (SPSR_svc_write (Mk_SPSR_svc_Type (Sail.BitVec.updateSubrange (← (SPSR_svc_read ())) (N -i 1) 0 (Sail.BitVec.extractLsb value_name (N -i 1) 0))))
      else
      (do
      if ((questionMark == M32_Monitor) : Bool)
      then writeReg SPSR_mon (Sail.BitVec.updateSubrange (← readReg SPSR_mon) (N -i 1) 0 (Sail.BitVec.extractLsb value_name (N -i 1) 0))
      else
      (do
      if ((questionMark == M32_Abort) : Bool)
      then writeReg SPSR_abt (Sail.BitVec.updateSubrange (← readReg SPSR_abt) (N -i 1) 0 (Sail.BitVec.extractLsb value_name (N -i 1) 0))
      else
      (do
      if ((questionMark == M32_Hyp) : Bool)
      then (SPSR_hyp_write (Mk_SPSR_hyp_Type (Sail.BitVec.updateSubrange (← (SPSR_hyp_read ())) (N -i 1) 0 (Sail.BitVec.extractLsb value_name (N -i 1) 0))))
      else
      (do
      if ((questionMark == M32_Undef) : Bool)
      then writeReg SPSR_und (Sail.BitVec.updateSubrange (← readReg SPSR_und) (N -i 1) 0 (Sail.BitVec.extractLsb value_name (N -i 1) 0))
      else (Unreachable ()))))))))
  else
    (do
      sail_assert (N == 64) "src/v8_base.sail:9839.22-9839.23"
      let questionMark ← do (pure (← readReg PSTATE).EL)
      if ((questionMark == EL1) : Bool)
      then writeReg SPSR_EL1 (Sail.BitVec.updateSubrange (← readReg SPSR_EL1) (N -i 1) 0 (Sail.BitVec.extractLsb value_name (N -i 1) 0))
      else
      (do
      if ((questionMark == EL2) : Bool)
      then writeReg SPSR_EL2 (Sail.BitVec.updateSubrange (← readReg SPSR_EL2) (N -i 1) 0 (Sail.BitVec.extractLsb value_name (N -i 1) 0))
      else
      (do
      if ((questionMark == EL3) : Bool)
      then writeReg SPSR_EL3 (Sail.BitVec.updateSubrange (← readReg SPSR_EL3) (N -i 1) 0 (Sail.BitVec.extractLsb value_name (N -i 1) 0))
      else (Unreachable ()))))

def SynchronizeContext (_ : Unit) : Unit :=
  ()

def SynchronizeErrors (_ : Unit) : Unit :=
  ()

def AArch64_TakeExceptionInDebugState (target_el : (BitVec 2)) (exception_in : ExceptionRecord) : SailM Unit := do
  sail_assert (←(((pure (HaveEL target_el)) <&&> (do
    (pure (! (← (ELUsingAArch32 target_el)))))) <&&> (do
    (pure ((BitVec.toNat target_el) ≥b (BitVec.toNat (← readReg PSTATE).EL)))))) "src/v8_base.sail:9865.105-9865.106"
  sail_assert (←((pure (target_el != EL3)) <||> (do
    (pure ((_get_EDSCR_Type_SDD (← (EDSCR_read ()))) == 0#1))))) "src/v8_base.sail:9866.54-9866.55"
  let except : ExceptionRecord := exception_in
  let sync_errors ← (( do (undefined_bool ()) ) : SailM Bool )
  let sync_errors ← (( do
    if ((← (HaveIESB ())) : Bool)
    then
      (do
        let sync_errors ← do (pure ((_get_SCTLRType_IESB (← (SCTLR_read target_el))) == 1#1))
        let sync_errors ← (( do
          if ((← (HaveDoubleFaultExt ())) : Bool)
          then (do ((pure sync_errors) <||> (do (pure ((((_get_SCR_EL3_Type_EA (← readReg SCR_EL3)) +++ (_get_SCR_EL3_Type_NMEA (← readReg SCR_EL3))) == 0b11#2) && (target_el == EL3))))))
          else (pure sync_errors) ) : SailM Bool )
        if ((! (← (ConstrainUnpredictableBool Unpredictable_IESBinDebug))) : Bool)
        then (pure false)
        else (pure sync_errors))
    else (pure false) ) : SailM Bool )
  let _ ← (( do
    if ((←((HaveTME ()) <&&> (do
         (pure ((← readReg TSTATE).depth >b 0))))) : Bool)
    then
      (do
        let cause ← (( do (undefined_TMFailure ()) ) : SailM TMFailure )
        let cause : TMFailure :=
          match except.exceptype with
          | .Exception_SoftwareBreakpoint => TMFailure_DBG
          | .Exception_Breakpoint => TMFailure_DBG
          | .Exception_Watchpoint => TMFailure_DBG
          | .Exception_SoftwareStep => TMFailure_DBG
          | _ => TMFailure_ERR
        let cause := cause
        (FailTransaction cause false))
    else (pure ()) ) : SailM Unit )
  let _ : Unit := (SynchronizeContext ())
  let from_32 ← (( do (UsingAArch32 ()) ) : SailM Bool )
  let _ ← (( do
    if (from_32 : Bool)
    then (AArch64_MaybeZeroRegisterUppers ())
    else (pure ()) ) : SailM Unit )
  let _ ← (( do
    if ((←(((pure from_32) <&&> (do
         (HaveSME ()))) <&&> (do
         (pure ((← readReg PSTATE).SM == 1#1))))) : Bool)
    then (ResetSVEState ())
    else (MaybeZeroSVEUppers target_el) ) : SailM Unit )
  (AArch64_ReportException except target_el)
  let _ ← (( do
    if ((← (HaveGCS ())) : Bool)
    then writeReg PSTATE { (← readReg PSTATE) with EXLOCK := 0#1 }
    else (pure ()) ) : SailM Unit )
  writeReg PSTATE { (← readReg PSTATE) with EL := target_el }
  writeReg PSTATE { (← readReg PSTATE) with nRW := 0#1 }
  writeReg PSTATE { (← readReg PSTATE) with SP := 1#1 }
  (SPSR_set (N := 64) (← (__UNKNOWN_bits 64)))
  (ELR_set__1 (← (__UNKNOWN_bits 64)))
  let split_vec ← do (__UNKNOWN_bits 5)
  writeReg PSTATE { (← readReg PSTATE) with SS := (Sail.BitVec.extractLsb split_vec 4 4) }
  writeReg PSTATE { (← readReg PSTATE) with D := (Sail.BitVec.extractLsb split_vec 3 3) }
  writeReg PSTATE { (← readReg PSTATE) with A := (Sail.BitVec.extractLsb split_vec 2 2) }
  writeReg PSTATE { (← readReg PSTATE) with I := (Sail.BitVec.extractLsb split_vec 1 1) }
  writeReg PSTATE { (← readReg PSTATE) with F := (Sail.BitVec.extractLsb split_vec 0 0) }
  writeReg PSTATE { (← readReg PSTATE) with IL := 0#1 }
  let _ ← (( do
    if (from_32 : Bool)
    then
      (do
        writeReg PSTATE { (← readReg PSTATE) with IT := 0b00000000#8 }
        writeReg PSTATE { (← readReg PSTATE) with T := 0#1 })
    else (pure ()) ) : SailM Unit )
  let _ ← (( do
    if ((←(((HavePANExt ()) <&&> (do
         ((pure ((← readReg PSTATE).EL == EL1)) <||> (do
           ((pure ((← readReg PSTATE).EL == EL2)) <&&> (do
             (ELIsInHost EL0))))))) <&&> (do
         (pure ((_get_SCTLRType_SPAN (← (SCTLR_read__1 ()))) == 0#1))))) : Bool)
    then writeReg PSTATE { (← readReg PSTATE) with PAN := 1#1 }
    else (pure ()) ) : SailM Unit )
  let _ ← (( do
    if ((← (HaveUAOExt ())) : Bool)
    then writeReg PSTATE { (← readReg PSTATE) with UAO := 0#1 }
    else (pure ()) ) : SailM Unit )
  let _ ← (( do
    if ((← (HaveBTIExt ())) : Bool)
    then writeReg PSTATE { (← readReg PSTATE) with BTYPE := 0b00#2 }
    else (pure ()) ) : SailM Unit )
  let _ ← (( do
    if ((← (HaveSSBSExt ())) : Bool)
    then writeReg PSTATE { (← readReg PSTATE) with SSBS := ← (do (__UNKNOWN_bit ())) }
    else (pure ()) ) : SailM Unit )
  let _ ← (( do
    if ((← (HaveMTEExt ())) : Bool)
    then writeReg PSTATE { (← readReg PSTATE) with TCO := 1#1 }
    else (pure ()) ) : SailM Unit )
  writeReg DLR_EL0 (← (__UNKNOWN_bits 64))
  writeReg DSPSR_EL0 (Mk_DSPSR_EL0_Type (← (__UNKNOWN_bits 64)))
  (EDSCR_write (_update_EDSCR_Type_ERR (← (EDSCR_read ())) 1#1))
  (UpdateEDSCRFields ())
  let _ : Unit :=
    if (sync_errors : Bool)
    then (SynchronizeErrors ())
    else ()
  (EndOfInstruction ())

/-- Type quantifiers: k_trappedsyscallinst : Bool -/
def BRBEException (erec : ExceptionRecord) (preferred_exception_return : (BitVec 64)) (target_address_in : (BitVec 64)) (target_el : (BitVec 2)) (trappedsyscallinst : Bool) : SailM Unit := SailME.run do
  let target_address : (BitVec 64) := target_address_in
  let except : Exception := erec.exceptype
  let iss : (BitVec 25) := erec.syndrome
  let questionMark := target_el
  if ((questionMark == EL3) : Bool)
  then
    (do
      if ((←((pure (! (← (HaveBRBEv1p1 ())))) <||> (do
           (pure ((_get_MDCR_EL3_Type_E3BREC (← readReg MDCR_EL3)) == (_get_MDCR_EL3_Type_E3BREW (← readReg MDCR_EL3))))))) : Bool)
      then SailME.throw (() : Unit)
      else (pure ()))
  else
  (do
  if ((questionMark == EL2) : Bool)
  then
    (do
      if (((_get_BRBCR_EL2_Type_EXCEPTION (← readReg BRBCR_EL2)) == 0#1) : Bool)
      then SailME.throw (() : Unit)
      else (pure ()))
  else
  (do
  if ((questionMark == EL1) : Bool)
  then
    (do
      if (((_get_BRBCR_EL1_Type_EXCEPTION (← readReg BRBCR_EL1)) == 0#1) : Bool)
      then SailME.throw (() : Unit)
      else (pure ()))
  else (pure ())))
  let source_valid ← (( do (BranchRecordAllowed (← readReg PSTATE).EL) ) : SailME Unit Bool )
  let target_valid ← (( do (BranchRecordAllowed target_el) ) : SailME Unit Bool )
  let branch_valid : Bool := (source_valid || target_valid)
  let _ ← (( do
    if (branch_valid : Bool)
    then
      (do
        let branch_type ← (( do (undefined_bitvector 6) ) : SailME Unit (BitVec 6) )
        let branch_type ← (( do
          match except with
          | .Exception_Uncategorized => (pure 0b100011#6)
          | .Exception_WFxTrap => (pure 0b100011#6)
          | .Exception_CP15RTTrap => (pure 0b100011#6)
          | .Exception_CP15RRTTrap => (pure 0b100011#6)
          | .Exception_CP14RTTrap => (pure 0b100011#6)
          | .Exception_CP14DTTrap => (pure 0b100011#6)
          | .Exception_AdvSIMDFPAccessTrap => (pure 0b100011#6)
          | .Exception_FPIDTrap => (pure 0b100011#6)
          | .Exception_PACTrap => (pure 0b100011#6)
          | .Exception_TSTARTAccessTrap => (pure 0b100011#6)
          | .Exception_CP14RRTTrap => (pure 0b100011#6)
          | .Exception_BranchTarget => (pure 0b101011#6)
          | .Exception_IllegalState => (pure 0b100011#6)
          | .Exception_SupervisorCall =>
            (if ((! trappedsyscallinst) : Bool)
            then (pure 0b100010#6)
            else (pure 0b100011#6))
          | .Exception_HypervisorCall => (pure 0b100010#6)
          | .Exception_MonitorCall =>
            (if ((! trappedsyscallinst) : Bool)
            then (pure 0b100010#6)
            else (pure 0b100011#6))
          | .Exception_SystemRegisterTrap => (pure 0b100011#6)
          | .Exception_SystemRegister128Trap => (pure 0b100011#6)
          | .Exception_SVEAccessTrap => (pure 0b100011#6)
          | .Exception_SMEAccessTrap => (pure 0b100011#6)
          | .Exception_ERetTrap => (pure 0b100011#6)
          | .Exception_PACFail => (pure 0b101100#6)
          | .Exception_InstructionAbort => (pure 0b101011#6)
          | .Exception_PCAlignment => (pure 0b101010#6)
          | .Exception_DataAbort => (pure 0b101100#6)
          | .Exception_NV2DataAbort => (pure 0b101100#6)
          | .Exception_SPAlignment => (pure 0b101010#6)
          | .Exception_FPTrappedException => (pure 0b100011#6)
          | .Exception_SError => (pure 0b100100#6)
          | .Exception_Breakpoint => (pure 0b100110#6)
          | .Exception_SoftwareStep => (pure 0b100110#6)
          | .Exception_Watchpoint => (pure 0b100111#6)
          | .Exception_NV2Watchpoint => (pure 0b100111#6)
          | .Exception_SoftwareBreakpoint => (pure 0b100110#6)
          | .Exception_IRQ => (pure 0b101110#6)
          | .Exception_FIQ => (pure 0b101111#6)
          | .Exception_MemCpyMemSet => (pure 0b100011#6)
          | .Exception_GCSFail =>
            (do
              if (((Sail.BitVec.extractLsb iss 23 20) == 0b0000#4) : Bool)
              then (pure 0b101100#6)
              else
              (do
              if (((Sail.BitVec.extractLsb iss 23 20) == 0b0001#4) : Bool)
              then (pure 0b101011#6)
              else
              (do
              if (((Sail.BitVec.extractLsb iss 23 20) == 0b0010#4) : Bool)
              then (pure 0b100011#6)
              else
                (do
                  (Unreachable ())
                  (pure branch_type)))))
          | _ =>
            (do
              (Unreachable ())
              (pure branch_type)) ) : SailME Unit (BitVec 6) )
        let ccu ← (( do (undefined_bitvector 1) ) : SailME Unit (BitVec 1) )
        let cc ← (( do (undefined_bitvector 14) ) : SailME Unit (BitVec 14) )
        let (cc, ccu) ← (( do
          let (tup__0, tup__1) ← do (BranchEncCycleCount ())
          let ccu : (BitVec 1) := tup__0
          let cc : (BitVec 14) := tup__1
          (pure (cc, ccu)) ) : SailME Unit ((BitVec 14) × (BitVec 1)) )
        let lastfailed ← (( do
          if ((← (HaveTME ())) : Bool)
          then (pure (_get_BRBFCR_EL1_Type_LASTFAILED (← readReg BRBFCR_EL1)))
          else (pure 0#1) ) : SailME Unit (BitVec 1) )
        let transactional ← (( do
          if ((←(((pure source_valid) <&&> (do
               (HaveTME ()))) <&&> (do
               (pure ((← readReg TSTATE).depth >b 0))))) : Bool)
          then (pure 1#1)
          else (pure 0#1) ) : SailME Unit (BitVec 1) )
        let el : (BitVec 2) :=
          if (target_valid : Bool)
          then target_el
          else 0b00#2
        let mispredict : (BitVec 1) := 0#1
        let sv : (BitVec 1) :=
          if (source_valid : Bool)
          then 1#1
          else 0#1
        let tv : (BitVec 1) :=
          if (target_valid : Bool)
          then 1#1
          else 0#1
        let source_address : (BitVec 64) :=
          if (source_valid : Bool)
          then preferred_exception_return
          else (Zeros (n := 64))
        let target_address ← (( do
          if ((! target_valid) : Bool)
          then (pure (Zeros (n := 64)))
          else (do (AArch64_BranchAddr target_address target_el)) ) : SailME Unit (BitVec 64) )
        (UpdateBranchRecordBuffer ccu cc lastfailed transactional branch_type el mispredict (sv +++ tv) source_address target_address)
        writeReg BRBFCR_EL1 (Sail.BitVec.updateSubrange (← readReg BRBFCR_EL1) 6 6 0#1)
        (PMUEvent PMU_EVENT_BRB_FILTRATE))
    else (pure ()) ) : SailME Unit Unit )
  writeReg __last_branch_valid branch_valid

def undefined_EDECCR_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def undefined_OSECCR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def EDECCR_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _EDECCR ) : SailM EDECCR_Type )
  (pure (Sail.BitVec.updateSubrange r 31 0 (BitVec.slice (← readReg OSECCR_EL1) 0 32)))

def undefined_EDESR_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def HaveExtendedECDebugEvents (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_Debugv8p2)

def Havev8p8Debug (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_Debugv8p8)

/-- Type quantifiers: k_exception_entry : Bool -/
def CheckExceptionCatch (exception_entry : Bool) : SailM Unit := do
  let ctrl ← (( do (undefined_bitvector 2) ) : SailM (BitVec 2) )
  let exception_exit ← (( do (undefined_bool ()) ) : SailM Bool )
  let increment_name ← (( do (undefined_int ()) ) : SailM Int )
  let ss ← (( do (SecurityStateAtEL (← readReg PSTATE).EL) ) : SailM SecurityState )
  let base : Nat := 0
  let base : Int :=
    match ss with
    | .SS_Secure => 0
    | .SS_NonSecure => 4
    | .SS_Realm => 16
    | .SS_Root => 0
  let base := base
  if ((← (HaltingAllowed ())) : Bool)
  then
    (do
      let halt ← (( do (undefined_bool ()) ) : SailM Bool )
      let halt ← (( do
        if ((← (HaveExtendedECDebugEvents ())) : Bool)
        then
          (do
            let exception_exit : Bool := (! exception_entry)
            let increment_name :=
              if ((BEq.beq ss SS_Realm) : Bool)
              then 4
              else 8
            let ctrl ← (( do (pure ((BitVec.join1 [(BitVec.access (← (EDECCR_read ())) (((BitVec.toNat (← readReg PSTATE).EL) +i base) +i increment_name))]) +++ (BitVec.join1 [(BitVec.access (← (EDECCR_read ())) ((BitVec.toNat (← readReg PSTATE).EL) +i base))]))) ) : SailM (BitVec 2) )
            match (ctrl : BitVec 2) with
            | 0b00 => (pure false)
            | 0b01 => (pure true)
            | 0b10 => (pure (exception_exit == true))
            | _ => (pure (exception_entry == true)))
        else (do (pure ((BitVec.join1 [(BitVec.access (← (EDECCR_read ())) ((BitVec.toNat (← readReg PSTATE).EL) +i base))]) == 1#1))) ) : SailM Bool )
      if (halt : Bool)
      then
        (do
          if (((← (Havev8p8Debug ())) && exception_entry) : Bool)
          then writeReg EDESR (Sail.BitVec.updateSubrange (← readReg EDESR) 3 3 1#1)
          else (Halt DebugHalt_ExceptionCatch))
      else (pure ()))
  else (pure ())

def HaveNV2Ext (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_NV2)

def HaveNVExt (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_NV)

def InsertIESBBeforeException (el : (BitVec 2)) : SailM Bool := do
  ((HaveIESB ()) <&&> (do
    (__IMPDEF_boolean "Has Implicit Error Synchronization Barrier before Exception")))

def VBAR_NS_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _VBAR_NS ) : SailM VBAR_Type )
  (pure (Sail.BitVec.updateSubrange r 31 0 (BitVec.slice (← readReg VBAR_EL1) 0 32)))

def VBAR_read__2 (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do (undefined_bitvector 32) ) : SailM VBAR_Type )
  if ((←((ELUsingAArch32 EL3) <&&> (do
       (pure (BEq.beq (← (CurrentSecurityState ())) SS_Secure))))) : Bool)
  then (do readReg VBAR_S)
  else (do (VBAR_NS_read ()))

def VBAR_read (regime : (BitVec 2)) : SailM (BitVec 64) := do
  let r ← (( do (undefined_bitvector 64) ) : SailM (BitVec 64) )
  let questionMark := regime
  if ((questionMark == EL1) : Bool)
  then (do readReg VBAR_EL1)
  else
  (do
  if ((questionMark == EL2) : Bool)
  then (do readReg VBAR_EL2)
  else
  (do
  if ((questionMark == EL3) : Bool)
  then (do readReg VBAR_EL3)
  else
    (do
      (Unreachable ())
      (pure r))))

def VBAR_read__1 (_ : Unit) : SailM (BitVec 64) := do
  (VBAR_read (← (S1TranslationRegime__1 ())))

def FIQPending (_ : Unit) : (Bool × Bool) :=
  (false, false)

def __GIC_InterruptPending (_ : Unit) : SailM Bool := do
  (pure (is_some (← readReg __GIC_Pending)))

def IRQPending (_ : Unit) : SailM (Bool × Bool) := do
  (pure ((← (__GIC_InterruptPending ())), false))

def IsPhysicalSErrorPending (_ : Unit) : Bool :=
  false

def AArch64_PendingUnmaskedPhysicalInterrupts (mask_in : (BitVec 3)) : SailM (Bool × Bool × Bool) := do
  let fiq ← (( do (undefined_bool ()) ) : SailM Bool )
  let fiq_nmi ← (( do (undefined_bool ()) ) : SailM Bool )
  let irq ← (( do (undefined_bool ()) ) : SailM Bool )
  let irq_nmi ← (( do (undefined_bool ()) ) : SailM Bool )
  let mask : (BitVec 3) := mask_in
  let se_pending : (BitVec 1) :=
    if ((IsPhysicalSErrorPending ()) : Bool)
    then 1#1
    else 0#1
  let (irq, irq_nmi) ← (( do
    let (tup__0, tup__1) ← do (IRQPending ())
    let irq : Bool := tup__0
    let irq_nmi : Bool := tup__1
    (pure (irq, irq_nmi)) ) : SailM (Bool × Bool) )
  let (fiq, fiq_nmi) : (Bool × Bool) :=
    let (tup__0, tup__1) := ((FIQPending ()) : (Bool × Bool))
    let fiq : Bool := tup__0
    let fiq_nmi : Bool := tup__1
    (fiq, fiq_nmi)
  let irq_pending : (BitVec 1) :=
    if (irq : Bool)
    then 1#1
    else 0#1
  let fiq_pending : (BitVec 1) :=
    if (fiq : Bool)
    then 1#1
    else 0#1
  let allintmask ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
  let (allintmask, mask) ← (( do
    if ((←((HaveFeatNMI ()) <&&> (do
         (pure ((_get_SCTLRType_NMI (← (SCTLR_read__1 ()))) == 1#1))))) : Bool)
    then
      (do
        let allintmask ← do (pure ((← readReg PSTATE).ALLINT ||| ((← readReg PSTATE).SP &&& (_get_SCTLRType_SPINTMASK (← (SCTLR_read__1 ()))))))
        let mask ← (( do
          if ((((← readReg PSTATE).EL == EL0) || (allintmask == 0#1)) : Bool)
          then
            (let mask : (BitVec 3) :=
              if (irq_nmi : Bool)
              then (BitVec.update mask 1 (Bit 0#1))
              else mask
            if (fiq_nmi : Bool)
            then (pure (BitVec.update mask 0 (Bit 0#1)))
            else (pure mask))
          else (pure mask) ) : SailM (BitVec 3) )
        (pure (allintmask, mask)))
    else
      (let allintmask : (BitVec 1) := 0#1
      (pure (allintmask, mask))) ) : SailM ((BitVec 1) × (BitVec 3)) )
  let pending : (BitVec 3) := ((se_pending +++ irq_pending) +++ fiq_pending)
  let mask ← (( do
    if ((← (EL2Enabled ())) : Bool)
    then
      (do
        let mask_override ← (( do (undefined_bitvector 3) ) : SailM (BitVec 3) )
        let mask_override ← (( do
          if ((←(((HaveVirtHostExt ()) <&&> (do
               (pure ((_get_HCR_EL2_Type_E2H (← readReg HCR_EL2)) == 1#1)))) <&&> (do
               (pure ((_get_HCR_EL2_Type_TGE (← readReg HCR_EL2)) == 1#1))))) : Bool)
          then (pure 0b000#3)
          else
          (do
          if (((_get_HCR_EL2_Type_TGE (← readReg HCR_EL2)) == 1#1) : Bool)
          then (pure 0b111#3)
          else (do (pure ((_get_HCR_EL2_Type_AMO (← readReg HCR_EL2)) +++ ((_get_HCR_EL2_Type_IMO (← readReg HCR_EL2)) +++ (_get_HCR_EL2_Type_FMO (← readReg HCR_EL2))))))) ) : SailM (BitVec 3) )
        if ((←((pure ((← readReg PSTATE).EL == EL0)) <||> (do
             (pure ((← readReg PSTATE).EL == EL1))))) : Bool)
        then (pure (mask &&& (Complement.complement mask_override)))
        else
        (do
        if (((← readReg PSTATE).EL == EL2) : Bool)
        then
          (do
            if ((←((pure (! (← (ELUsingAArch32 EL2)))) <&&> (do
                 (pure ((_get_HCR_EL2_Type_TGE (← readReg HCR_EL2)) == 0#1))))) : Bool)
            then (pure (mask ||| (Complement.complement mask_override)))
            else (pure mask))
        else (pure mask)))
    else (pure mask) ) : SailM (BitVec 3) )
  let mask ← (( do
    if ((HaveEL EL3) : Bool)
    then
      (do
        if (((← readReg PSTATE).EL != EL3) : Bool)
        then (do (pure (mask &&& (Complement.complement ((_get_SCR_EL3_Type_EA (← readReg SCR_EL3)) +++ ((_get_SCR_EL3_Type_IRQ (← readReg SCR_EL3)) +++ (_get_SCR_EL3_Type_FIQ (← readReg SCR_EL3))))))))
        else (do (pure (mask ||| (Complement.complement ((_get_SCR_EL3_Type_EA (← readReg SCR_EL3)) +++ ((_get_SCR_EL3_Type_IRQ (← readReg SCR_EL3)) +++ (_get_SCR_EL3_Type_FIQ (← readReg SCR_EL3)))))))))
    else (pure mask) ) : SailM (BitVec 3) )
  let mask ← (( do
    if ((((← readReg PSTATE).EL != EL0) && (allintmask == 1#1)) : Bool)
    then
      (do
        if (((← readReg PSTATE).EL == EL1) : Bool)
        then
          (do
            let mask ← (( do
              if ((←((pure ((_get_HCR_EL2_Type_FMO (← readReg HCR_EL2)) == 0#1)) <&&> (do
                   (pure ((_get_SCR_EL3_Type_FIQ (← readReg SCR_EL3)) == 0#1))))) : Bool)
              then (pure (BitVec.update mask 0 (Bit 1#1)))
              else (pure mask) ) : SailM (BitVec 3) )
            if ((←((pure ((_get_HCR_EL2_Type_IMO (← readReg HCR_EL2)) == 0#1)) <&&> (do
                 (pure ((_get_SCR_EL3_Type_IRQ (← readReg SCR_EL3)) == 0#1))))) : Bool)
            then (pure (BitVec.update mask 1 (Bit 1#1)))
            else (pure mask))
        else
        (do
        if (((← readReg PSTATE).EL == EL2) : Bool)
        then
          (do
            let mask ← (( do
              if (((_get_HCR_EL2_Type_FMO (← readReg HCR_EL2)) == 1#1) : Bool)
              then (pure (BitVec.update mask 0 (Bit 1#1)))
              else (pure mask) ) : SailM (BitVec 3) )
            if (((_get_HCR_EL2_Type_IMO (← readReg HCR_EL2)) == 1#1) : Bool)
            then (pure (BitVec.update mask 1 (Bit 1#1)))
            else (pure mask))
        else
          (do
            let mask ← (( do
              if (((_get_SCR_EL3_Type_FIQ (← readReg SCR_EL3)) == 1#1) : Bool)
              then (pure (BitVec.update mask 0 (Bit 1#1)))
              else (pure mask) ) : SailM (BitVec 3) )
            if (((_get_SCR_EL3_Type_IRQ (← readReg SCR_EL3)) == 1#1) : Bool)
            then (pure (BitVec.update mask 1 (Bit 1#1)))
            else (pure mask))))
    else (pure mask) ) : SailM (BitVec 3) )
  let unmasked_pending : (BitVec 3) := (pending &&& (Complement.complement mask))
  (pure (((BitVec.join1 [(BitVec.access unmasked_pending 2)]) == 1#1), ((BitVec.join1 [(BitVec.access unmasked_pending 1)]) == 1#1), ((BitVec.join1 [(BitVec.access unmasked_pending 0)]) == 1#1)))

def EffectiveEA (_ : Unit) : SailM (BitVec 1) := do
  if ((←((Halted ()) <&&> (do
       (pure ((_get_EDSCR_Type_SDD (← (EDSCR_read ()))) == 0#1))))) : Bool)
  then (pure 0#1)
  else
  (do
  if ((← (HaveAArch64 ())) : Bool)
  then (pure (_get_SCR_EL3_Type_EA (← readReg SCR_EL3)))
  else (pure (_get_SCR_Type_EA (← readReg SCR))))

def AArch32_PendingUnmaskedPhysicalInterrupts (_ : Unit) : SailM (Bool × Bool × Bool) := do
  let fiq ← (( do (undefined_bool ()) ) : SailM Bool )
  let irq ← (( do (undefined_bool ()) ) : SailM Bool )
  let mask_override ← (( do (undefined_bitvector 3) ) : SailM (BitVec 3) )
  if ((←((pure (HaveEL EL3)) <&&> (do
       (pure (! (← (ELUsingAArch32 EL3))))))) : Bool)
  then (AArch64_PendingUnmaskedPhysicalInterrupts ((← readReg PSTATE).A +++ ((← readReg PSTATE).I +++ (← readReg PSTATE).F)))
  else
    (do
      let se_pending : (BitVec 1) :=
        if ((IsPhysicalSErrorPending ()) : Bool)
        then 1#1
        else 0#1
      let irq ← (( do
        let (__tup_0, _) ← do (IRQPending ())
        (pure __tup_0) ) : SailM Bool )
      let fiq : Bool :=
        let (__tup_0, _) := (FIQPending ())
        __tup_0
      let irq_pending : (BitVec 1) :=
        if (irq : Bool)
        then 1#1
        else 0#1
      let fiq_pending : (BitVec 1) :=
        if (fiq : Bool)
        then 1#1
        else 0#1
      let pending : (BitVec 3) := ((se_pending +++ irq_pending) +++ fiq_pending)
      let mask ← (( do (pure ((← readReg PSTATE).A +++ ((← readReg PSTATE).I +++ (← readReg PSTATE).F))) ) : SailM (BitVec 3) )
      let mask ← (( do
        if ((←(((pure ((← readReg PSTATE).EL == EL0)) <||> (do
             (pure ((← readReg PSTATE).EL == EL1)))) <&&> (do
             (EL2Enabled ())))) : Bool)
        then
          (do
            let mask_override ← (( do
              if (((_get_HCR_Type_TGE (← (HCR_read ()))) == 1#1) : Bool)
              then (pure 0b111#3)
              else (pure ((_get_HCR_Type_AMO (← (HCR_read ()))) +++ ((_get_HCR_Type_IMO (← (HCR_read ()))) +++ (_get_HCR_Type_FMO (← (HCR_read ())))))) ) : SailM (BitVec 3) )
            (pure (mask &&& (Complement.complement mask_override))))
        else (pure mask) ) : SailM (BitVec 3) )
      let mask ← (( do
        if ((←((pure (HaveEL EL3)) <&&> (do
             (pure (bne (← (CurrentSecurityState ())) SS_Secure))))) : Bool)
        then
          (do
            if (((← readReg PSTATE).EL != EL3) : Bool)
            then
              (do
                let mask ← (( do
                  if ((←((pure ((_get_SCR_Type_FIQ (← readReg SCR)) == 1#1)) <&&> (do
                       ((pure ((_get_SCR_Type_FW (← readReg SCR)) == 0#1)) <||> (do
                         (pure ((_get_HCR_Type_FMO (← (HCR_read ()))) == 1#1))))))) : Bool)
                  then (pure (BitVec.update mask 0 (Bit 0#1)))
                  else (pure mask) ) : SailM (BitVec 3) )
                let mask ← (( do
                  if ((←((pure ((_get_SCR_Type_IRQ (← readReg SCR)) == 1#1)) <&&> (do
                       (pure ((_get_HCR_Type_IMO (← (HCR_read ()))) == 1#1))))) : Bool)
                  then (pure (BitVec.update mask 1 (Bit 0#1)))
                  else (pure mask) ) : SailM (BitVec 3) )
                if ((←((pure ((← (EffectiveEA ())) == 1#1)) <&&> (do
                     ((pure ((_get_SCR_Type_AW (← readReg SCR)) == 0#1)) <||> (do
                       (pure ((_get_HCR_Type_AMO (← (HCR_read ()))) == 1#1))))))) : Bool)
                then (pure (BitVec.update mask 2 (Bit 0#1)))
                else (pure mask))
            else (pure mask))
        else (pure mask) ) : SailM (BitVec 3) )
      let unmasked_pending : (BitVec 3) := (pending &&& (Complement.complement mask))
      (pure (((BitVec.join1 [(BitVec.access unmasked_pending 2)]) == 1#1), ((BitVec.join1 [(BitVec.access unmasked_pending 1)]) == 1#1), ((BitVec.join1 [(BitVec.access unmasked_pending 0)]) == 1#1))))

/-- Type quantifiers: k_iesb_req : Bool -/
def TakeUnmaskedPhysicalSErrorInterrupts (iesb_req : Bool) : SailM Unit := do
  if ((← (UsingAArch32 ())) : Bool)
  then
    (do
      let (AA, IRQ, FIQ) ← do (AArch32_PendingUnmaskedPhysicalInterrupts ())
      if (AA : Bool)
      then (ThrowSError iesb_req)
      else (pure ()))
  else
    (do
      let (SE, IRQ, FIQ) ← do (AArch64_PendingUnmaskedPhysicalInterrupts ((← readReg PSTATE).A +++ ((← readReg PSTATE).I +++ (← readReg PSTATE).F)))
      if (SE : Bool)
      then (ThrowSError iesb_req)
      else (pure ()))

/-- Type quantifiers: vect_offset_in : Int -/
def AArch64_TakeException (target_el : (BitVec 2)) (exception_in : ExceptionRecord) (preferred_exception_return : (BitVec 64)) (vect_offset_in : Int) : SailM Unit := do
  sail_assert (←(((pure (HaveEL target_el)) <&&> (do
    (pure (! (← (ELUsingAArch32 target_el)))))) <&&> (do
    (pure ((BitVec.toNat target_el) ≥b (BitVec.toNat (← readReg PSTATE).EL)))))) "src/v8_base.sail:10356.105-10356.106"
  if ((← (Halted ())) : Bool)
  then (do (AArch64_TakeExceptionInDebugState target_el exception_in))
  else
    (do
      let except : ExceptionRecord := exception_in
      let sync_errors ← (( do (undefined_bool ()) ) : SailM Bool )
      let iesb_req ← (( do (undefined_bool ()) ) : SailM Bool )
      let (iesb_req, sync_errors) ← (( do
        if ((← (HaveIESB ())) : Bool)
        then
          (do
            let sync_errors ← do (pure ((_get_SCTLRType_IESB (← (SCTLR_read target_el))) == 1#1))
            let sync_errors ← (( do
              if ((← (HaveDoubleFaultExt ())) : Bool)
              then (do ((pure sync_errors) <||> (do (pure ((((_get_SCR_EL3_Type_EA (← readReg SCR_EL3)) +++ (_get_SCR_EL3_Type_NMEA (← readReg SCR_EL3))) == 0b11#2) && (target_el == EL3))))))
              else (pure sync_errors) ) : SailM Bool )
            let (iesb_req, sync_errors) ← (( do
              if ((←((pure sync_errors) <&&> (do
                   (InsertIESBBeforeException target_el)))) : Bool)
              then
                (do
                  let _ : Unit := (SynchronizeErrors ())
                  let iesb_req : Bool := false
                  let sync_errors : Bool := false
                  (TakeUnmaskedPhysicalSErrorInterrupts iesb_req)
                  (pure (iesb_req, sync_errors)))
              else (pure (iesb_req, sync_errors)) ) : SailM (Bool × Bool) )
            (pure (iesb_req, sync_errors)))
        else
          (let sync_errors : Bool := false
          (pure (iesb_req, sync_errors))) ) : SailM (Bool × Bool) )
      let _ ← (( do
        if ((←((HaveTME ()) <&&> (do
             (pure ((← readReg TSTATE).depth >b 0))))) : Bool)
        then
          (do
            let cause ← (( do (undefined_TMFailure ()) ) : SailM TMFailure )
            let cause : TMFailure :=
              match except.exceptype with
              | .Exception_SoftwareBreakpoint => TMFailure_DBG
              | .Exception_Breakpoint => TMFailure_DBG
              | .Exception_Watchpoint => TMFailure_DBG
              | .Exception_SoftwareStep => TMFailure_DBG
              | _ => TMFailure_ERR
            let cause := cause
            (FailTransaction cause false))
        else (pure ()) ) : SailM Unit )
      let _ : Unit := (SynchronizeContext ())
      let from_32 ← (( do (UsingAArch32 ()) ) : SailM Bool )
      let _ ← (( do
        if (from_32 : Bool)
        then (AArch64_MaybeZeroRegisterUppers ())
        else (pure ()) ) : SailM Unit )
      let _ ← (( do
        if ((←(((pure from_32) <&&> (do
             (HaveSME ()))) <&&> (do
             (pure ((← readReg PSTATE).SM == 1#1))))) : Bool)
        then (ResetSVEState ())
        else (MaybeZeroSVEUppers target_el) ) : SailM Unit )
      let vect_offset : Int := vect_offset_in
      let vect_offset ← (( do
        if (((BitVec.toNat target_el) >b (BitVec.toNat (← readReg PSTATE).EL)) : Bool)
        then
          (do
            let lower_32 ← (( do (undefined_bool ()) ) : SailM Bool )
            let lower_32 ← (( do
              if ((target_el == EL3) : Bool)
              then
                (do
                  if ((← (EL2Enabled ())) : Bool)
                  then (do (ELUsingAArch32 EL2))
                  else (do (ELUsingAArch32 EL1)))
              else
              (do
              if (((←((IsInHost ()) <&&> (do
                     (pure ((← readReg PSTATE).EL == EL0))))) && (target_el == EL2)) : Bool)
              then (do (ELUsingAArch32 EL0))
              else (do (ELUsingAArch32 (BitVec.subInt target_el 1)))) ) : SailM Bool )
            (pure (vect_offset +i (if (lower_32 : Bool)
                then (BitVec.toNat 0x600#12)
                else (BitVec.toNat 0x400#12)))))
        else
        (do
        if (((← readReg PSTATE).SP == 1#1) : Bool)
        then (pure (vect_offset +i (BitVec.toNat 0x200#12)))
        else (pure vect_offset)) ) : SailM Int )
      let vect_offset := vect_offset
      let spsr ← (( do (GetPSRFromPSTATE AArch64_NonDebugState 64) ) : SailM (BitVec 64) )
      let spsr ← (( do
        if ((←((pure (((← readReg PSTATE).EL == EL1) && (target_el == EL1))) <&&> (do
             (EL2Enabled ())))) : Bool)
        then
          (do
            if ((←((HaveNV2Ext ()) <&&> (do
                 ((pure (((_get_HCR_EL2_Type_NV (← readReg HCR_EL2)) +++ ((_get_HCR_EL2_Type_NV1 (← readReg HCR_EL2)) +++ (_get_HCR_EL2_Type_NV2 (← readReg HCR_EL2)))) == 0b100#3)) <||> (do
                   (pure (((_get_HCR_EL2_Type_NV (← readReg HCR_EL2)) +++ ((_get_HCR_EL2_Type_NV1 (← readReg HCR_EL2)) +++ (_get_HCR_EL2_Type_NV2 (← readReg HCR_EL2)))) == 0b111#3))))))) : Bool)
            then (pure (Sail.BitVec.updateSubrange spsr 3 2 0b10#2))
            else
            (do
            if ((←((HaveNVExt ()) <&&> (do
                 (pure (((_get_HCR_EL2_Type_NV (← readReg HCR_EL2)) +++ (_get_HCR_EL2_Type_NV1 (← readReg HCR_EL2))) == 0b10#2))))) : Bool)
            then (pure (Sail.BitVec.updateSubrange spsr 3 2 0b10#2))
            else (pure spsr)))
        else (pure spsr) ) : SailM (BitVec 64) )
      let spsr ← (( do
        if ((←((HaveBTIExt ()) <&&> (do
             (pure (! (← (UsingAArch32 ()))))))) : Bool)
        then
          (do
            let zero_btype ← (( do (undefined_bool ()) ) : SailM Bool )
            let zero_btype ← (( do
              if (((BEq.beq except.exceptype Exception_SError) || ((BEq.beq except.exceptype Exception_IRQ) || ((BEq.beq except.exceptype Exception_FIQ) || ((BEq.beq except.exceptype Exception_SoftwareStep) || ((BEq.beq except.exceptype Exception_PCAlignment) || ((BEq.beq except.exceptype Exception_InstructionAbort) || ((BEq.beq except.exceptype Exception_Breakpoint) || ((BEq.beq except.exceptype Exception_VectorCatch) || ((BEq.beq except.exceptype Exception_SoftwareBreakpoint) || ((BEq.beq except.exceptype Exception_IllegalState) || (BEq.beq except.exceptype Exception_BranchTarget))))))))))) : Bool)
              then (pure false)
              else (do (ConstrainUnpredictableBool Unpredictable_ZEROBTYPE)) ) : SailM Bool )
            if (zero_btype : Bool)
            then (pure (Sail.BitVec.updateSubrange spsr 11 10 0b00#2))
            else (pure spsr))
        else (pure spsr) ) : SailM (BitVec 64) )
      let except ← (( do
        if ((((← (HaveNV2Ext ())) && (BEq.beq except.exceptype Exception_NV2DataAbort)) && (target_el == EL3)) : Bool)
        then (pure { except with exceptype := Exception_DataAbort })
        else (pure except) ) : SailM ExceptionRecord )
      let _ ← (( do
        if ((! ((BEq.beq except.exceptype Exception_IRQ) || (BEq.beq except.exceptype Exception_FIQ))) : Bool)
        then (AArch64_ReportException except target_el)
        else (pure ()) ) : SailM Unit )
      let _ ← (( do
        if ((← (HaveBRBExt ())) : Bool)
        then (BRBEException except preferred_exception_return ((Sail.BitVec.extractLsb (← (VBAR_read target_el)) 63 11) +++ (integer_subrange vect_offset 10 0)) target_el except.trappedsyscallinst)
        else (pure ()) ) : SailM Unit )
      let _ ← (( do
        if ((← (HaveGCS ())) : Bool)
        then
          (do
            if (((← readReg PSTATE).EL == target_el) : Bool)
            then
              (do
                if ((← (GetCurrentEXLOCKEN ())) : Bool)
                then writeReg PSTATE { (← readReg PSTATE) with EXLOCK := 1#1 }
                else writeReg PSTATE { (← readReg PSTATE) with EXLOCK := 0#1 })
            else writeReg PSTATE { (← readReg PSTATE) with EXLOCK := 0#1 })
        else (pure ()) ) : SailM Unit )
      writeReg PSTATE { (← readReg PSTATE) with EL := target_el }
      writeReg PSTATE { (← readReg PSTATE) with nRW := 0#1 }
      writeReg PSTATE { (← readReg PSTATE) with SP := 1#1 }
      (SPSR_set (N := 64) spsr)
      (ELR_set__1 preferred_exception_return)
      writeReg PSTATE { (← readReg PSTATE) with SS := 0#1 }
      let _ ← (( do
        if ((←((HaveFeatNMI ()) <&&> (do
             (pure (! (← (ELUsingAArch32 target_el))))))) : Bool)
        then writeReg PSTATE { (← readReg PSTATE) with ALLINT := ← (do (pure (Complement.complement (_get_SCTLRType_SPINTMASK (← (SCTLR_read__1 ())))))) }
        else (pure ()) ) : SailM Unit )
      writeReg PSTATE { (← readReg PSTATE) with D := (Sail.BitVec.extractLsb 0b1111#4 3 3) }
      writeReg PSTATE { (← readReg PSTATE) with A := (Sail.BitVec.extractLsb 0b1111#4 2 2) }
      writeReg PSTATE { (← readReg PSTATE) with I := (Sail.BitVec.extractLsb 0b1111#4 1 1) }
      writeReg PSTATE { (← readReg PSTATE) with F := (Sail.BitVec.extractLsb 0b1111#4 0 0) }
      writeReg PSTATE { (← readReg PSTATE) with IL := 0#1 }
      let _ ← (( do
        if (from_32 : Bool)
        then
          (do
            writeReg PSTATE { (← readReg PSTATE) with IT := 0b00000000#8 }
            writeReg PSTATE { (← readReg PSTATE) with T := 0#1 })
        else (pure ()) ) : SailM Unit )
      let _ ← (( do
        if ((←(((HavePANExt ()) <&&> (do
             ((pure ((← readReg PSTATE).EL == EL1)) <||> (do
               ((pure ((← readReg PSTATE).EL == EL2)) <&&> (do
                 (ELIsInHost EL0))))))) <&&> (do
             (pure ((_get_SCTLRType_SPAN (← (SCTLR_read__1 ()))) == 0#1))))) : Bool)
        then writeReg PSTATE { (← readReg PSTATE) with PAN := 1#1 }
        else (pure ()) ) : SailM Unit )
      let _ ← (( do
        if ((← (HaveUAOExt ())) : Bool)
        then writeReg PSTATE { (← readReg PSTATE) with UAO := 0#1 }
        else (pure ()) ) : SailM Unit )
      let _ ← (( do
        if ((← (HaveBTIExt ())) : Bool)
        then writeReg PSTATE { (← readReg PSTATE) with BTYPE := 0b00#2 }
        else (pure ()) ) : SailM Unit )
      let _ ← (( do
        if ((← (HaveSSBSExt ())) : Bool)
        then writeReg PSTATE { (← readReg PSTATE) with SSBS := ← (do (pure (_get_SCTLRType_DSSBS (← (SCTLR_read__1 ()))))) }
        else (pure ()) ) : SailM Unit )
      let _ ← (( do
        if ((← (HaveMTEExt ())) : Bool)
        then writeReg PSTATE { (← readReg PSTATE) with TCO := 1#1 }
        else (pure ()) ) : SailM Unit )
      let branch_conditional : Bool := false
      (BranchTo ((Sail.BitVec.extractLsb (← (VBAR_read__1 ())) 63 11) +++ (integer_subrange vect_offset 10 0)) BranchType_EXCEPTION branch_conditional)
      (CheckExceptionCatch true)
      let _ ← (( do
        if (sync_errors : Bool)
        then
          (do
            let _ : Unit := (SynchronizeErrors ())
            let iesb_req : Bool := true
            (TakeUnmaskedPhysicalSErrorInterrupts iesb_req))
        else (pure ()) ) : SailM Unit )
      (EndOfInstruction ()))

def ExceptionSyndrome (exceptype : Exception) : SailM ExceptionRecord := do
  let r ← (( do (undefined_ExceptionRecord ()) ) : SailM ExceptionRecord )
  let r : ExceptionRecord := { r with exceptype := exceptype }
  let r : ExceptionRecord := { r with syndrome := (Zeros (n := 25)) }
  let r : ExceptionRecord := { r with syndrome2 := (Zeros (n := 24)) }
  let r : ExceptionRecord := { r with vaddress := (Zeros (n := 64)) }
  let r : ExceptionRecord := { r with ipavalid := false }
  let r : ExceptionRecord := { r with NS := 0#1 }
  let r : ExceptionRecord := { r with ipaddress := (Zeros (n := 56)) }
  let r ← do (pure { r with paddress := ← (do (pure { r.paddress with paspace := ← (do (__UNKNOWN_PASpace ())) })) })
  let r ← do (pure { r with paddress := ← (do (pure { r.paddress with address := ← (do (__UNKNOWN_bits 56)) })) })
  (pure { r with trappedsyscallinst := false })

def AArch32_CurrentCond (_ : Unit) : SailM (BitVec 4) := do
  readReg __currentCond

def ConditionSyndrome (_ : Unit) : SailM (BitVec 5) := do
  let cond ← (( do (undefined_bitvector 4) ) : SailM (BitVec 4) )
  let syndrome ← (( do (undefined_bitvector 5) ) : SailM (BitVec 5) )
  if ((← (UsingAArch32 ())) : Bool)
  then
    (do
      let cond ← (( do (AArch32_CurrentCond ()) ) : SailM (BitVec 4) )
      if (((← readReg PSTATE).T == 0#1) : Bool)
      then
        (do
          let syndrome : (BitVec 5) := (BitVec.update syndrome 4 (Bit 1#1))
          if ((←((ConditionHolds cond) <&&> (do
               (ConstrainUnpredictableBool Unpredictable_ESRCONDPASS)))) : Bool)
          then (pure (Sail.BitVec.updateSubrange syndrome 3 0 0b1110#4))
          else (pure (Sail.BitVec.updateSubrange syndrome 3 0 cond)))
      else
      (do
      if ((← (__IMPDEF_boolean "Condition valid for trapped T32")) : Bool)
      then
        (let syndrome : (BitVec 5) := (BitVec.update syndrome 4 (Bit 1#1))
        (pure (Sail.BitVec.updateSubrange syndrome 3 0 cond)))
      else
        (do
          let syndrome : (BitVec 5) := (BitVec.update syndrome 4 (Bit 0#1))
          (pure (Sail.BitVec.updateSubrange syndrome 3 0 (← (__UNKNOWN_bits 4)))))))
  else
    (let syndrome : (BitVec 5) := (BitVec.update syndrome 4 (Bit 1#1))
    (pure (Sail.BitVec.updateSubrange syndrome 3 0 0b1110#4)))

def EL3SDDUndefPriority (_ : Unit) : SailM Bool := do
  (((Halted ()) <&&> (do
    (pure ((_get_EDSCR_Type_SDD (← (EDSCR_read ()))) == 1#1)))) <&&> (do
    (__IMPDEF_boolean "EL3 trap priority when SDD == '1'")))

def EL3SDDUndef (_ : Unit) : SailM Bool := do
  ((Halted ()) <&&> (do
    (pure ((_get_EDSCR_Type_SDD (← (EDSCR_read ()))) == 1#1))))

def InStreamingMode (_ : Unit) : SailM Bool := do
  ((HaveSME ()) <&&> (do
    (pure ((← readReg PSTATE).SM == 1#1))))

/-- Type quantifiers: k_N : Nat, shift : Int, k_N ≥ 0 -/
def ROL (x : (BitVec k_N)) (shift : Int) : SailM (BitVec k_N) := do
  sail_assert ((shift ≥b 0) && (shift ≤b (Sail.BitVec.length x))) "src/v8_base.sail:12606.35-12606.36"
  if ((shift == 0) : Bool)
  then (pure x)
  else (pure (ROR x ((Sail.BitVec.length x) -i shift)))

def SHAchoose (x : (BitVec 32)) (y : (BitVec 32)) (z : (BitVec 32)) : (BitVec 32) :=
  (((y ^^^ z) &&& x) ^^^ z)

def SHAmajority (x : (BitVec 32)) (y : (BitVec 32)) (z : (BitVec 32)) : (BitVec 32) :=
  ((x &&& y) ||| ((x ||| y) &&& z))

def SHAhashSIGMA0 (x : (BitVec 32)) : (BitVec 32) :=
  (((ROR x 2) ^^^ (ROR x 13)) ^^^ (ROR x 22))

def SHAhashSIGMA1 (x : (BitVec 32)) : (BitVec 32) :=
  (((ROR x 6) ^^^ (ROR x 11)) ^^^ (ROR x 25))

/-- Type quantifiers: k_part1 : Bool -/
def SHA256hash (x_in : (BitVec 128)) (y_in : (BitVec 128)) (w : (BitVec 128)) (part1 : Bool) : SailM (BitVec 128) := do
  let chs ← (( do (undefined_bitvector 32) ) : SailM (BitVec 32) )
  let maj ← (( do (undefined_bitvector 32) ) : SailM (BitVec 32) )
  let t ← (( do (undefined_bitvector 32) ) : SailM (BitVec 32) )
  let x : (BitVec 128) := x_in
  let y : (BitVec 128) := y_in
  let (chs, maj, t, x, y) ← (( do
    let loop_e_lower := 0
    let loop_e_upper := 3
    let mut loop_vars := (chs, maj, t, x, y)
    for e in [loop_e_lower:loop_e_upper:1]i do
      let (chs, maj, t, x, y) := loop_vars
      loop_vars ← do
        let chs : (BitVec 32) := (SHAchoose (Sail.BitVec.extractLsb y 31 0) (Sail.BitVec.extractLsb y 63 32) (Sail.BitVec.extractLsb y 95 64))
        let maj : (BitVec 32) := (SHAmajority (Sail.BitVec.extractLsb x 31 0) (Sail.BitVec.extractLsb x 63 32) (Sail.BitVec.extractLsb x 95 64))
        let t ← do (pure ((((Sail.BitVec.extractLsb y 127 96) + (SHAhashSIGMA1 (Sail.BitVec.extractLsb y 31 0))) + chs) + (← (Elem_read w e 32))))
        let x : (BitVec 128) := (Sail.BitVec.updateSubrange x 127 96 (t + (Sail.BitVec.extractLsb x 127 96)))
        let y : (BitVec 128) := (Sail.BitVec.updateSubrange y 127 96 ((t + (SHAhashSIGMA0 (Sail.BitVec.extractLsb x 31 0))) + maj))
        let split_vec ← do (ROL (y +++ x) 32)
        let y : (BitVec 128) := (Sail.BitVec.extractLsb split_vec 255 128)
        let x : (BitVec 128) := (Sail.BitVec.extractLsb split_vec 127 0)
        (pure (chs, maj, t, x, y))
    (pure loop_vars) ) : SailM ((BitVec 32) × (BitVec 32) × (BitVec 32) × (BitVec 128) × (BitVec 128)) )
  if (part1 : Bool)
  then (pure x)
  else (pure y)

/-- Type quantifiers: N : Nat, i : Int, 0 ≤ (N - 1) -/
def SignedSatQ (i : Int) (N : Nat) : SailM ((BitVec N) × Bool) := do
  let result ← (( do (undefined_int ()) ) : SailM Int )
  let saturated ← (( do (undefined_bool ()) ) : SailM Bool )
  let (result, saturated) : (Int × Bool) :=
    if ((i >b ((2 ^i (N -i 1)) -i 1)) : Bool)
    then
      (let result : Int := ((2 ^i (N -i 1)) -i 1)
      let saturated : Bool := true
      (result, saturated))
    else
      (let (result, saturated) : (Int × Bool) :=
        if ((i <b (Neg.neg (2 ^i (N -i 1)))) : Bool)
        then
          (let result : Int := (Neg.neg (2 ^i (N -i 1)))
          let saturated : Bool := true
          (result, saturated))
        else
          (let result : Int := i
          let saturated : Bool := false
          (result, saturated))
      (result, saturated))
  let result := result
  (pure ((integer_subrange result (N -i 1) 0), saturated))

/-- Type quantifiers: N : Nat, i : Int, 0 ≤ (N - 1) -/
def UnsignedSatQ (i : Int) (N : Nat) : SailM ((BitVec N) × Bool) := do
  let result ← (( do (undefined_int ()) ) : SailM Int )
  let saturated ← (( do (undefined_bool ()) ) : SailM Bool )
  let (result, saturated) : (Int × Bool) :=
    if ((i >b ((2 ^i N) -i 1)) : Bool)
    then
      (let result : Int := ((2 ^i N) -i 1)
      let saturated : Bool := true
      (result, saturated))
    else
      (let (result, saturated) : (Int × Bool) :=
        if ((i <b 0) : Bool)
        then
          (let result : Int := 0
          let saturated : Bool := true
          (result, saturated))
        else
          (let result : Int := i
          let saturated : Bool := false
          (result, saturated))
      (result, saturated))
  let result := result
  (pure ((integer_subrange result (N -i 1) 0), saturated))

/-- Type quantifiers: N : Nat, i : Int, k_is_unsigned : Bool, N ≥ 0 -/
def SatQ (i : Int) (N : Nat) (is_unsigned : Bool) : SailM ((BitVec N) × Bool) := do
  let result ← (( do (undefined_bitvector N) ) : SailM (BitVec N) )
  let sat ← (( do (undefined_bool ()) ) : SailM Bool )
  let (result, sat) ← (( do
    let (tup__0, tup__1) ← do
      if (is_unsigned : Bool)
      then
        (do
          sail_assert (0 ≤b (N -i 1)) "src/v8_base.sail:13218.38-13218.39"
          (UnsignedSatQ i N))
      else
        (do
          sail_assert (0 ≤b (N -i 1)) "src/v8_base.sail:13221.38-13221.39"
          (SignedSatQ i N))
    let result : (BitVec N) := tup__0
    let sat : Bool := tup__1
    (pure (result, sat)) ) : SailM ((BitVec N) × Bool) )
  (pure (result, sat))

def AArch32_ExceptionClass (exceptype : Exception) : SailM (Int × (BitVec 1)) := do
  let il_is_valid : Bool := true
  let ec ← (( do (undefined_int ()) ) : SailM Int )
  let (ec, il_is_valid) ← (( do
    match exceptype with
    | .Exception_Uncategorized =>
      (let ec : Int := (BitVec.toNat 0x00#8)
      let il_is_valid : Bool := false
      (pure (ec, il_is_valid)))
    | .Exception_WFxTrap =>
      (let ec : Int := (BitVec.toNat 0x01#8)
      (pure (ec, il_is_valid)))
    | .Exception_CP15RTTrap =>
      (let ec : Int := (BitVec.toNat 0x03#8)
      (pure (ec, il_is_valid)))
    | .Exception_CP15RRTTrap =>
      (let ec : Int := (BitVec.toNat 0x04#8)
      (pure (ec, il_is_valid)))
    | .Exception_CP14RTTrap =>
      (let ec : Int := (BitVec.toNat 0x05#8)
      (pure (ec, il_is_valid)))
    | .Exception_CP14DTTrap =>
      (let ec : Int := (BitVec.toNat 0x06#8)
      (pure (ec, il_is_valid)))
    | .Exception_AdvSIMDFPAccessTrap =>
      (let ec : Int := (BitVec.toNat 0x07#8)
      (pure (ec, il_is_valid)))
    | .Exception_FPIDTrap =>
      (let ec : Int := (BitVec.toNat 0x08#8)
      (pure (ec, il_is_valid)))
    | .Exception_PACTrap =>
      (let ec : Int := (BitVec.toNat 0x09#8)
      (pure (ec, il_is_valid)))
    | .Exception_TSTARTAccessTrap =>
      (let ec : Int := (BitVec.toNat 0x1B#8)
      (pure (ec, il_is_valid)))
    | .Exception_GPC =>
      (let ec : Int := (BitVec.toNat 0x1E#8)
      (pure (ec, il_is_valid)))
    | .Exception_CP14RRTTrap =>
      (let ec : Int := (BitVec.toNat 0x0C#8)
      (pure (ec, il_is_valid)))
    | .Exception_BranchTarget =>
      (let ec : Int := (BitVec.toNat 0x0D#8)
      (pure (ec, il_is_valid)))
    | .Exception_IllegalState =>
      (let ec : Int := (BitVec.toNat 0x0E#8)
      let il_is_valid : Bool := false
      (pure (ec, il_is_valid)))
    | .Exception_SupervisorCall =>
      (let ec : Int := (BitVec.toNat 0x11#8)
      (pure (ec, il_is_valid)))
    | .Exception_HypervisorCall =>
      (let ec : Int := (BitVec.toNat 0x12#8)
      (pure (ec, il_is_valid)))
    | .Exception_MonitorCall =>
      (let ec : Int := (BitVec.toNat 0x13#8)
      (pure (ec, il_is_valid)))
    | .Exception_InstructionAbort =>
      (let ec : Int := (BitVec.toNat 0x20#8)
      let il_is_valid : Bool := false
      (pure (ec, il_is_valid)))
    | .Exception_PCAlignment =>
      (let ec : Int := (BitVec.toNat 0x22#8)
      let il_is_valid : Bool := false
      (pure (ec, il_is_valid)))
    | .Exception_DataAbort =>
      (let ec : Int := (BitVec.toNat 0x24#8)
      (pure (ec, il_is_valid)))
    | .Exception_NV2DataAbort =>
      (let ec : Int := (BitVec.toNat 0x25#8)
      (pure (ec, il_is_valid)))
    | .Exception_FPTrappedException =>
      (let ec : Int := (BitVec.toNat 0x28#8)
      (pure (ec, il_is_valid)))
    | _ =>
      (do
        (Unreachable ())
        (pure (ec, il_is_valid))) ) : SailM (Int × Bool) )
  let ec ← (( do
    if ((←((pure ((ec == (BitVec.toNat 0x20#8)) || ((ec == (BitVec.toNat 0x24#8)) : Bool))) <&&> (do
         (pure ((← readReg PSTATE).EL == EL2))))) : Bool)
    then (pure (ec +i 1))
    else (pure ec) ) : SailM Int )
  let ec := ec
  let il ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
  let il ← (( do
    if (il_is_valid : Bool)
    then
      (do
        if (((← (ThisInstrLength ())) == 32) : Bool)
        then (pure 1#1)
        else (pure 0#1))
    else (pure 1#1) ) : SailM (BitVec 1) )
  (pure (ec, il))

def HDFAR_write (value_name : (BitVec 32)) : SailM Unit := do
  let r : HDFAR_Type := value_name
  writeReg FAR_EL2 (Sail.BitVec.updateSubrange (← readReg FAR_EL2) 31 0 (BitVec.slice r 0 32))
  writeReg _HDFAR r

def HIFAR_write (value_name : (BitVec 32)) : SailM Unit := do
  let r : HIFAR_Type := value_name
  writeReg FAR_EL2 (Sail.BitVec.updateSubrange (← readReg FAR_EL2) 63 32 (BitVec.slice r 0 32))
  writeReg _HIFAR r

def undefined_HPFAR_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def Mk_HPFAR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v

def HPFAR_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _HPFAR ) : SailM HPFAR_Type )
  (pure (Sail.BitVec.updateSubrange r 31 0 (BitVec.slice (← readReg HPFAR_EL2) 0 32)))

def HPFAR_write (value_name : (BitVec 32)) : SailM Unit := do
  let r : HPFAR_Type := value_name
  writeReg HPFAR_EL2 (Sail.BitVec.updateSubrange (← readReg HPFAR_EL2) 31 0 (BitVec.slice r 0 32))
  writeReg _HPFAR r

def undefined_HSR_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def Mk_HSR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v

def HSR_write (value_name : (BitVec 32)) : SailM Unit := do
  let r : HSR_Type := value_name
  writeReg ESR_EL2 (Sail.BitVec.updateSubrange (← readReg ESR_EL2) 31 0 (BitVec.slice r 0 32))
  writeReg _HSR r

def AArch32_ReportHypEntry (except : ExceptionRecord) : SailM Unit := do
  let ec ← (( do (undefined_int ()) ) : SailM Int )
  let il ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
  let exceptype : Exception := except.exceptype
  let (ec, il) ← (( do
    let (tup__0, tup__1) ← do (AArch32_ExceptionClass exceptype)
    let ec : Int := tup__0
    let il : (BitVec 1) := tup__1
    (pure (ec, il)) ) : SailM (Int × (BitVec 1)) )
  let ec := ec
  let iss : (BitVec 25) := except.syndrome
  let iss2 : (BitVec 24) := except.syndrome2
  let il : (BitVec 1) :=
    if ((((ec == (BitVec.toNat 0x24#8)) || ((ec == (BitVec.toNat 0x25#8)) : Bool)) && ((BitVec.join1 [(BitVec.access iss 24)]) == 0#1)) : Bool)
    then 1#1
    else il
  let il := il
  (HSR_write (Mk_HSR_Type (((integer_subrange ec 5 0) +++ il) +++ iss)))
  let _ ← (( do
    if (((BEq.beq exceptype Exception_InstructionAbort) || (BEq.beq exceptype Exception_PCAlignment)) : Bool)
    then
      (do
        (HIFAR_write (Sail.BitVec.extractLsb except.vaddress 31 0))
        (HDFAR_write (← (__UNKNOWN_bits 32))))
    else
    (do
    if ((BEq.beq exceptype Exception_DataAbort) : Bool)
    then
      (do
        (HIFAR_write (← (__UNKNOWN_bits 32)))
        (HDFAR_write (Sail.BitVec.extractLsb except.vaddress 31 0)))
    else (pure ())) ) : SailM Unit )
  if (except.ipavalid : Bool)
  then (HPFAR_write (Mk_HPFAR_Type (Sail.BitVec.updateSubrange (← (HPFAR_read ())) 31 4 (Sail.BitVec.extractLsb except.ipaddress 39 12))))
  else (HPFAR_write (Mk_HPFAR_Type (Sail.BitVec.updateSubrange (← (HPFAR_read ())) 31 4 (← (__UNKNOWN_bits 28)))))

def ELR_hyp_write (value_name : (BitVec 32)) : SailM Unit := do
  let r : ELR_hyp_Type := value_name
  writeReg ELR_EL2 (Sail.BitVec.updateSubrange (← readReg ELR_EL2) 31 0 (BitVec.slice r 0 32))
  writeReg _ELR_hyp r

def AArch32_EnterHypModeInDebugState (except : ExceptionRecord) : SailM Unit := do
  let _ : Unit := (SynchronizeContext ())
  sail_assert (←(((pure (HaveEL EL2)) <&&> (do
    (pure (BEq.beq (← (CurrentSecurityState ())) SS_NonSecure)))) <&&> (do
    (ELUsingAArch32 EL2)))) "src/v8_base.sail:13905.87-13905.88"
  (AArch32_ReportHypEntry except)
  (AArch32_WriteMode M32_Hyp)
  (SPSR_set (N := 32) (← (__UNKNOWN_bits 32)))
  (ELR_hyp_write (← (__UNKNOWN_bits 32)))
  writeReg PSTATE { (← readReg PSTATE) with T := 1#1 }
  let split_vec ← do (__UNKNOWN_bits 4)
  writeReg PSTATE { (← readReg PSTATE) with SS := (Sail.BitVec.extractLsb split_vec 3 3) }
  writeReg PSTATE { (← readReg PSTATE) with A := (Sail.BitVec.extractLsb split_vec 2 2) }
  writeReg PSTATE { (← readReg PSTATE) with I := (Sail.BitVec.extractLsb split_vec 1 1) }
  writeReg PSTATE { (← readReg PSTATE) with F := (Sail.BitVec.extractLsb split_vec 0 0) }
  (DLR_write (← (__UNKNOWN_bits 32)))
  (DSPSR_write (Mk_DSPSR_Type (← (__UNKNOWN_bits 32))))
  writeReg PSTATE { (← readReg PSTATE) with E := ← (do (pure (_get_HSCTLR_Type_EE (← (HSCTLR_read ()))))) }
  writeReg PSTATE { (← readReg PSTATE) with IL := 0#1 }
  writeReg PSTATE { (← readReg PSTATE) with IT := 0b00000000#8 }
  let _ ← (( do
    if ((← (HaveSSBSExt ())) : Bool)
    then writeReg PSTATE { (← readReg PSTATE) with SSBS := ← (do (__UNKNOWN_bit ())) }
    else (pure ()) ) : SailM Unit )
  (EDSCR_write (_update_EDSCR_Type_ERR (← (EDSCR_read ())) 1#1))
  (UpdateEDSCRFields ())
  (EndOfInstruction ())

def HVBAR_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _HVBAR ) : SailM HVBAR_Type )
  (pure (Sail.BitVec.updateSubrange r 31 0 (BitVec.slice (← readReg VBAR_EL2) 0 32)))

/-- Type quantifiers: vect_offset : Int -/
def AArch32_EnterHypMode (except : ExceptionRecord) (preferred_exception_return : (BitVec 32)) (vect_offset : Int) : SailM Unit := do
  let _ : Unit := (SynchronizeContext ())
  sail_assert (←(((pure (HaveEL EL2)) <&&> (do
    (pure (BEq.beq (← (CurrentSecurityState ())) SS_NonSecure)))) <&&> (do
    (ELUsingAArch32 EL2)))) "src/v8_base.sail:13942.87-13942.88"
  if ((← (Halted ())) : Bool)
  then (do (AArch32_EnterHypModeInDebugState except))
  else
    (do
      let spsr ← (( do (GetPSRFromPSTATE AArch32_NonDebugState 32) ) : SailM (BitVec 32) )
      let _ ← (( do
        if ((! ((BEq.beq except.exceptype Exception_IRQ) || (BEq.beq except.exceptype Exception_FIQ))) : Bool)
        then (AArch32_ReportHypEntry except)
        else (pure ()) ) : SailM Unit )
      (AArch32_WriteMode M32_Hyp)
      (SPSR_set (N := 32) spsr)
      (ELR_hyp_write preferred_exception_return)
      writeReg PSTATE { (← readReg PSTATE) with T := ← (do (pure (_get_HSCTLR_Type_TE (← (HSCTLR_read ()))))) }
      writeReg PSTATE { (← readReg PSTATE) with SS := 0#1 }
      let _ ← (( do
        if ((←((pure (! (HaveEL EL3))) <||> (do
             (pure ((_get_SCRType_EA (← (SCR_GEN_read ()))) == 0#1))))) : Bool)
        then writeReg PSTATE { (← readReg PSTATE) with A := 1#1 }
        else (pure ()) ) : SailM Unit )
      let _ ← (( do
        if ((←((pure (! (HaveEL EL3))) <||> (do
             (pure ((_get_SCRType_IRQ (← (SCR_GEN_read ()))) == 0#1))))) : Bool)
        then writeReg PSTATE { (← readReg PSTATE) with I := 1#1 }
        else (pure ()) ) : SailM Unit )
      let _ ← (( do
        if ((←((pure (! (HaveEL EL3))) <||> (do
             (pure ((_get_SCRType_FIQ (← (SCR_GEN_read ()))) == 0#1))))) : Bool)
        then writeReg PSTATE { (← readReg PSTATE) with F := 1#1 }
        else (pure ()) ) : SailM Unit )
      writeReg PSTATE { (← readReg PSTATE) with E := ← (do (pure (_get_HSCTLR_Type_EE (← (HSCTLR_read ()))))) }
      writeReg PSTATE { (← readReg PSTATE) with IL := 0#1 }
      writeReg PSTATE { (← readReg PSTATE) with IT := 0b00000000#8 }
      let _ ← (( do
        if ((← (HaveSSBSExt ())) : Bool)
        then writeReg PSTATE { (← readReg PSTATE) with SSBS := ← (do (pure (_get_HSCTLR_Type_DSSBS (← (HSCTLR_read ()))))) }
        else (pure ()) ) : SailM Unit )
      let branch_conditional : Bool := false
      (BranchTo ((Sail.BitVec.extractLsb (← (HVBAR_read ())) 31 5) +++ (integer_subrange vect_offset 4 0)) BranchType_EXCEPTION branch_conditional)
      (CheckExceptionCatch true)
      (EndOfInstruction ()))

/-- Type quantifiers: n : Int -/
def Rmode_set (n : Int) (mode : (BitVec 5)) (value_name : (BitVec 32)) : SailM Unit := do
  sail_assert ((n ≥b 0) && (n ≤b 14)) "src/v8_base.sail:13980.27-13980.28"
  let _ ← (( do
    if ((bne (← (CurrentSecurityState ())) SS_Secure) : Bool)
    then sail_assert (mode != M32_Monitor) "src/v8_base.sail:13982.34-13982.35"
    else (pure ()) ) : SailM Unit )
  sail_assert (! (← (BadMode mode))) "src/v8_base.sail:13984.34-13984.35"
  if ((mode == M32_Monitor) : Bool)
  then
    (do
      if ((n == 13) : Bool)
      then writeReg SP_mon value_name
      else
      (do
      if ((n == 14) : Bool)
      then writeReg LR_mon value_name
      else (set_R_bits n 31 0 value_name)))
  else
  (do
  if ((←((HaveAArch64 ()) <&&> (do
       (ConstrainUnpredictableBool Unpredictable_ZEROUPPER)))) : Bool)
  then (set_R (← (LookUpRIndex n mode)) (Sail.BitVec.zeroExtend value_name 64))
  else (set_R_bits (← (LookUpRIndex n mode)) 31 0 value_name))

/-- Type quantifiers: n : Int -/
def R_set (n : Int) (value_name : (BitVec 32)) : SailM Unit := do
  (Rmode_set n (← readReg PSTATE).M value_name)

def AArch32_EnterModeInDebugState (target_mode : (BitVec 5)) : SailM Unit := do
  let _ : Unit := (SynchronizeContext ())
  sail_assert (←((ELUsingAArch32 EL1) <&&> (do
    (pure ((← readReg PSTATE).EL != EL2))))) "src/v8_base.sail:14014.49-14014.50"
  let _ ← (( do
    if (((← readReg PSTATE).M == M32_Monitor) : Bool)
    then writeReg SCR (Sail.BitVec.updateSubrange (← readReg SCR) 0 0 0#1)
    else (pure ()) ) : SailM Unit )
  (AArch32_WriteMode target_mode)
  (SPSR_set (N := 32) (← (__UNKNOWN_bits 32)))
  (R_set 14 (← (__UNKNOWN_bits 32)))
  writeReg PSTATE { (← readReg PSTATE) with T := 1#1 }
  let split_vec ← do (__UNKNOWN_bits 4)
  writeReg PSTATE { (← readReg PSTATE) with SS := (Sail.BitVec.extractLsb split_vec 3 3) }
  writeReg PSTATE { (← readReg PSTATE) with A := (Sail.BitVec.extractLsb split_vec 2 2) }
  writeReg PSTATE { (← readReg PSTATE) with I := (Sail.BitVec.extractLsb split_vec 1 1) }
  writeReg PSTATE { (← readReg PSTATE) with F := (Sail.BitVec.extractLsb split_vec 0 0) }
  (DLR_write (← (__UNKNOWN_bits 32)))
  (DSPSR_write (Mk_DSPSR_Type (← (__UNKNOWN_bits 32))))
  writeReg PSTATE { (← readReg PSTATE) with E := ← (do (pure (_get_SCTLR_Type_EE (← (SCTLR_read__2 ()))))) }
  writeReg PSTATE { (← readReg PSTATE) with IL := 0#1 }
  writeReg PSTATE { (← readReg PSTATE) with IT := 0b00000000#8 }
  let _ ← (( do
    if ((←((HavePANExt ()) <&&> (do
         (pure ((_get_SCTLR_Type_SPAN (← (SCTLR_read__2 ()))) == 0#1))))) : Bool)
    then writeReg PSTATE { (← readReg PSTATE) with PAN := 1#1 }
    else (pure ()) ) : SailM Unit )
  let _ ← (( do
    if ((← (HaveSSBSExt ())) : Bool)
    then writeReg PSTATE { (← readReg PSTATE) with SSBS := ← (do (__UNKNOWN_bit ())) }
    else (pure ()) ) : SailM Unit )
  (EDSCR_write (_update_EDSCR_Type_ERR (← (EDSCR_read ())) 1#1))
  (UpdateEDSCRFields ())
  (EndOfInstruction ())

def ExcVectorBase (_ : Unit) : SailM (BitVec 32) := do
  if (((_get_SCTLR_Type_V (← (SCTLR_read__2 ()))) == 1#1) : Bool)
  then (pure ((Ones (n := 16)) +++ (Zeros (n := 16))))
  else (pure ((Sail.BitVec.extractLsb (← (VBAR_read__2 ())) 31 5) +++ (Zeros (n := 5))))

/-- Type quantifiers: lr_offset : Int, vect_offset : Int -/
def AArch32_EnterMode (target_mode : (BitVec 5)) (preferred_exception_return : (BitVec 32)) (lr_offset : Int) (vect_offset : Int) : SailM Unit := do
  let _ : Unit := (SynchronizeContext ())
  sail_assert (←((ELUsingAArch32 EL1) <&&> (do
    (pure ((← readReg PSTATE).EL != EL2))))) "src/v8_base.sail:14054.49-14054.50"
  if ((← (Halted ())) : Bool)
  then (do (AArch32_EnterModeInDebugState target_mode))
  else
    (do
      let spsr ← (( do (GetPSRFromPSTATE AArch32_NonDebugState 32) ) : SailM (BitVec 32) )
      let _ ← (( do
        if (((← readReg PSTATE).M == M32_Monitor) : Bool)
        then writeReg SCR (Sail.BitVec.updateSubrange (← readReg SCR) 0 0 0#1)
        else (pure ()) ) : SailM Unit )
      (AArch32_WriteMode target_mode)
      (SPSR_set (N := 32) spsr)
      (R_set 14 (BitVec.addInt preferred_exception_return lr_offset))
      writeReg PSTATE { (← readReg PSTATE) with T := ← (do (pure (_get_SCTLR_Type_TE (← (SCTLR_read__2 ()))))) }
      writeReg PSTATE { (← readReg PSTATE) with SS := 0#1 }
      let _ ← (( do
        if ((target_mode == M32_FIQ) : Bool)
        then
          (do
            writeReg PSTATE { (← readReg PSTATE) with A := (Sail.BitVec.extractLsb 0b111#3 2 2) }
            writeReg PSTATE { (← readReg PSTATE) with I := (Sail.BitVec.extractLsb 0b111#3 1 1) }
            writeReg PSTATE { (← readReg PSTATE) with F := (Sail.BitVec.extractLsb 0b111#3 0 0) })
        else
        (do
        if (((target_mode == M32_Abort) || (target_mode == M32_IRQ)) : Bool)
        then
          (do
            writeReg PSTATE { (← readReg PSTATE) with A := (Sail.BitVec.extractLsb 0b11#2 1 1) }
            writeReg PSTATE { (← readReg PSTATE) with I := (Sail.BitVec.extractLsb 0b11#2 0 0) })
        else writeReg PSTATE { (← readReg PSTATE) with I := 1#1 }) ) : SailM Unit )
      writeReg PSTATE { (← readReg PSTATE) with E := ← (do (pure (_get_SCTLR_Type_EE (← (SCTLR_read__2 ()))))) }
      writeReg PSTATE { (← readReg PSTATE) with IL := 0#1 }
      writeReg PSTATE { (← readReg PSTATE) with IT := 0b00000000#8 }
      let _ ← (( do
        if ((←((HavePANExt ()) <&&> (do
             (pure ((_get_SCTLR_Type_SPAN (← (SCTLR_read__2 ()))) == 0#1))))) : Bool)
        then writeReg PSTATE { (← readReg PSTATE) with PAN := 1#1 }
        else (pure ()) ) : SailM Unit )
      let _ ← (( do
        if ((← (HaveSSBSExt ())) : Bool)
        then writeReg PSTATE { (← readReg PSTATE) with SSBS := ← (do (pure (_get_SCTLR_Type_DSSBS (← (SCTLR_read__2 ()))))) }
        else (pure ()) ) : SailM Unit )
      let branch_conditional : Bool := false
      (BranchTo ((Sail.BitVec.extractLsb (← (ExcVectorBase ())) 31 5) +++ (integer_subrange vect_offset 4 0)) BranchType_EXCEPTION branch_conditional)
      (CheckExceptionCatch true)
      (EndOfInstruction ()))

/-- Type quantifiers: N : Nat, List.elem N [16, 32, 64] -/
def FPInfinity (sign : (BitVec 1)) (N : Nat) : SailM (BitVec N) := do
  sail_assert ((N == 16) || ((N == 32) || (N == 64))) "src/v8_base.sail:15378.38-15378.39"
  let E :=
    if ((N == 16) : Bool)
    then 5
    else
    (if ((N == 32) : Bool)
    then 8
    else 11)
  let F := (N -i (E +i 1))
  let exp : (BitVec E) := (Ones (n := E))
  let frac : (BitVec F) := (Zeros (n := F))
  (pure ((sign +++ exp) +++ frac))

/-- Type quantifiers: N : Nat, List.elem N [16, 32, 64] -/
def FPMaxNormal (sign : (BitVec 1)) (N : Nat) : SailM (BitVec N) := do
  sail_assert ((N == 16) || ((N == 32) || (N == 64))) "src/v8_base.sail:15389.38-15389.39"
  let E :=
    if ((N == 16) : Bool)
    then 5
    else
    (if ((N == 32) : Bool)
    then 8
    else 11)
  let F := (N -i (E +i 1))
  let exp : (BitVec E) := ((Ones (n := (E -i 1))) +++ 0#1)
  let frac : (BitVec F) := (Ones (n := F))
  (pure ((sign +++ exp) +++ frac))

def AArch32_GeneralExceptionsToAArch64 (_ : Unit) : SailM Bool := do
  (((pure ((← readReg PSTATE).EL == EL0)) <&&> (do
    (pure (! (← (ELUsingAArch32 EL1)))))) <||> (do
    (((EL2Enabled ()) <&&> (do
      (pure (! (← (ELUsingAArch32 EL2)))))) <&&> (do
      (pure ((_get_HCR_EL2_Type_TGE (← readReg HCR_EL2)) == 1#1))))))

def AArch32_TakeUndefInstrException__1 (except : ExceptionRecord) : SailM Unit := do
  let route_to_hyp ← (( do (((pure ((← readReg PSTATE).EL == EL0)) <&&> (do (EL2Enabled ()))) <&&> (do (pure ((_get_HCR_Type_TGE (← (HCR_read ()))) == 1#1)))) ) : SailM Bool )
  let preferred_exception_return ← (( do (ThisInstrAddr 32) ) : SailM (BitVec 32) )
  let vect_offset := (BitVec.toNat 0x04#8)
  let lr_offset ← do
    if ((BEq.beq (← (CurrentInstrSet ())) InstrSet_A32) : Bool)
    then (pure 4)
    else (pure 2)
  if (((← readReg PSTATE).EL == EL2) : Bool)
  then (AArch32_EnterHypMode except preferred_exception_return vect_offset)
  else
  (do
  if (route_to_hyp : Bool)
  then (AArch32_EnterHypMode except preferred_exception_return (BitVec.toNat 0x14#8))
  else (AArch32_EnterMode M32_Undef preferred_exception_return lr_offset vect_offset))

def AArch32_TakeUndefInstrException (_ : Unit) : SailM Unit := do
  let except ← (( do (ExceptionSyndrome Exception_Uncategorized) ) : SailM ExceptionRecord )
  (AArch32_TakeUndefInstrException__1 except)

/-- Type quantifiers: k_is_ase : Bool -/
def AArch64_FPTrappedException (is_ase : Bool) (accumulated_exceptions : (BitVec 8)) : SailM Unit := do
  let except ← (( do (ExceptionSyndrome Exception_FPTrappedException) ) : SailM ExceptionRecord )
  let except ← (( do
    if (is_ase : Bool)
    then
      (do
        if ((← (__IMPDEF_boolean "vector instructions set TFV to 1")) : Bool)
        then (pure { except with syndrome := (BitVec.update except.syndrome 23 (Bit 1#1)) })
        else (pure { except with syndrome := (BitVec.update except.syndrome 23 (Bit 0#1)) }))
    else (pure { except with syndrome := (BitVec.update except.syndrome 23 (Bit 1#1)) }) ) : SailM ExceptionRecord )
  let except ← do (pure { except with syndrome := ← (do (pure (Sail.BitVec.updateSubrange except.syndrome 10 8 (← (__UNKNOWN_bits 3))))) })
  let except ← (( do
    if (((BitVec.join1 [(BitVec.access except.syndrome 23)]) == 1#1) : Bool)
    then
      (let split_vec := ((BitVec.join1 [(BitVec.access accumulated_exceptions 7)]) +++ (Sail.BitVec.extractLsb accumulated_exceptions 4 0))
      let except : ExceptionRecord := { except with syndrome := (Sail.BitVec.updateSubrange except.syndrome 7 7 (Sail.BitVec.extractLsb split_vec 5 5)) }
      (pure { except with syndrome := (Sail.BitVec.updateSubrange except.syndrome 4 0 (Sail.BitVec.extractLsb split_vec 4 0)) }))
    else
      (do
        let split_vec ← do (__UNKNOWN_bits 6)
        let except : ExceptionRecord := { except with syndrome := (Sail.BitVec.updateSubrange except.syndrome 7 7 (Sail.BitVec.extractLsb split_vec 5 5)) }
        (pure { except with syndrome := (Sail.BitVec.updateSubrange except.syndrome 4 0 (Sail.BitVec.extractLsb split_vec 4 0)) })) ) : SailM ExceptionRecord )
  let route_to_el2 ← (( do ((EL2Enabled ()) <&&> (do (pure ((_get_HCR_EL2_Type_TGE (← readReg HCR_EL2)) == 1#1)))) ) : SailM Bool )
  let preferred_exception_return ← (( do (ThisInstrAddr 64) ) : SailM (BitVec 64) )
  let vect_offset := (BitVec.toNat 0x0#4)
  if (((BitVec.toNat (← readReg PSTATE).EL) >b (BitVec.toNat EL1)) : Bool)
  then (AArch64_TakeException (← readReg PSTATE).EL except preferred_exception_return vect_offset)
  else
  (do
  if (route_to_el2 : Bool)
  then (AArch64_TakeException EL2 except preferred_exception_return vect_offset)
  else (AArch64_TakeException EL1 except preferred_exception_return vect_offset))

def undefined_FPEXC32_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_FPEXC_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def Mk_FPEXC_Type (v : (BitVec 32)) : (BitVec 32) :=
  v

def _update_FPEXC_Type_DEX (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 29 29 x)

def _update_FPEXC_Type_TFV (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 26 26 x)

def FPEXC_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _FPEXC ) : SailM FPEXC_Type )
  (pure (Sail.BitVec.updateSubrange r 31 0 (BitVec.slice (← readReg FPEXC32_EL2) 0 32)))

def FPEXC_write (value_name : (BitVec 32)) : SailM Unit := do
  let r : FPEXC_Type := value_name
  writeReg FPEXC32_EL2 (Sail.BitVec.updateSubrange (← readReg FPEXC32_EL2) 31 0 (BitVec.slice r 0 32))
  writeReg _FPEXC r

def AArch32_FPTrappedException (accumulated_exceptions : (BitVec 8)) : SailM Unit := do
  let element ← (( do (undefined_int ()) ) : SailM Int )
  let is_ase ← (( do (undefined_bool ()) ) : SailM Bool )
  let _ ← (( do
    if ((← (AArch32_GeneralExceptionsToAArch64 ())) : Bool)
    then
      (do
        let is_ase : Bool := false
        let element : Int := 0
        (AArch64_FPTrappedException is_ase accumulated_exceptions))
    else (pure ()) ) : SailM Unit )
  (FPEXC_write (_update_FPEXC_Type_DEX (← (FPEXC_read ())) 1#1))
  (FPEXC_write (_update_FPEXC_Type_TFV (← (FPEXC_read ())) 1#1))
  (FPEXC_write (Mk_FPEXC_Type (Sail.BitVec.updateSubrange (← (FPEXC_read ())) 7 7 (BitVec.slice ((BitVec.join1 [(BitVec.access accumulated_exceptions 7)]) +++ (Sail.BitVec.extractLsb accumulated_exceptions 4 0)) 5 1))))
  (FPEXC_write (Mk_FPEXC_Type (Sail.BitVec.updateSubrange (← (FPEXC_read ())) 4 0 (BitVec.slice ((BitVec.join1 [(BitVec.access accumulated_exceptions 7)]) +++ (Sail.BitVec.extractLsb accumulated_exceptions 4 0)) 0 5))))
  (FPEXC_write (Mk_FPEXC_Type (Sail.BitVec.updateSubrange (← (FPEXC_read ())) 10 8 0b111#3)))
  (AArch32_TakeUndefInstrException ())

def FPSCR_write (value_name : (BitVec 32)) : SailM Unit := do
  let r : FPSCR_Type := value_name
  writeReg FPSR (Sail.BitVec.updateSubrange (← readReg FPSR) 31 27 (BitVec.slice r 27 5))
  writeReg FPSR (BitVec.update (← readReg FPSR) 7 (Bit (BitVec.slice r 7 1)))
  writeReg FPSR (Sail.BitVec.updateSubrange (← readReg FPSR) 4 0 (BitVec.slice r 0 5))
  writeReg FPCR (Sail.BitVec.updateSubrange (← readReg FPCR) 26 15 (BitVec.slice r 15 12))
  writeReg FPCR (Sail.BitVec.updateSubrange (← readReg FPCR) 12 8 (BitVec.slice r 8 5))

def HaveSMEFullA64 (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_SME_FA64)

def IsFullA64Enabled (_ : Unit) : SailM Bool := SailME.run do
  if ((! (← (HaveSMEFullA64 ()))) : Bool)
  then (pure false)
  else
    (do
      let _ ← (( do
        if ((←(((pure ((← readReg PSTATE).EL == EL0)) <||> (do
             (pure ((← readReg PSTATE).EL == EL1)))) <&&> (do
             (pure (! (← (IsInHost ()))))))) : Bool)
        then
          (do
            if (((_get_SMCR_EL1_Type_FA64 (← readReg SMCR_EL1)) == 0#1) : Bool)
            then SailME.throw (false : Bool)
            else (pure ()))
        else (pure ()) ) : SailME Bool Unit )
      let _ ← (( do
        if ((←(((pure ((← readReg PSTATE).EL == EL0)) <||> (do
             ((pure ((← readReg PSTATE).EL == EL1)) <||> (do
               (pure ((← readReg PSTATE).EL == EL2)))))) <&&> (do
             (EL2Enabled ())))) : Bool)
        then
          (do
            if (((_get_SMCR_EL2_Type_FA64 (← readReg SMCR_EL2)) == 0#1) : Bool)
            then SailME.throw (false : Bool)
            else (pure ()))
        else (pure ()) ) : SailME Bool Unit )
      let _ ← (( do
        if ((HaveEL EL3) : Bool)
        then
          (do
            if (((_get_SMCR_EL3_Type_FA64 (← readReg SMCR_EL3)) == 0#1) : Bool)
            then SailME.throw (false : Bool)
            else (pure ()))
        else (pure ()) ) : SailME Bool Unit )
      (pure true))

def GetAccumulatedFPExceptions (_ : Unit) : SailM (BitVec 8) := do
  (__UNKNOWN_bits 8)

def IsASEInstruction (_ : Unit) : SailM Bool := do
  (__UNKNOWN_boolean ())

def SetAccumulatedFPExceptions (accumulated_exceptions : (BitVec 8)) : Unit :=
  ()

def FPProcessException (except : FPExc) (fpcr : (BitVec 64)) : SailM Unit := do
  let is_ase ← (( do (undefined_bool ()) ) : SailM Bool )
  let cumul : Nat := 0
  let cumul : Int :=
    match except with
    | .FPExc_InvalidOp => 0
    | .FPExc_DivideByZero => 1
    | .FPExc_Overflow => 2
    | .FPExc_Underflow => 3
    | .FPExc_Inexact => 4
    | .FPExc_InputDenorm => 7
  let cumul := cumul
  let enable := (cumul +i 8)
  if ((←((pure ((BitVec.join1 [(BitVec.access fpcr enable)]) == 1#1)) <&&> (do
       (((pure (! (← (HaveSME ())))) <||> (do
         (pure ((← readReg PSTATE).SM == 0#1)))) <||> (do
         (IsFullA64Enabled ())))))) : Bool)
  then
    (do
      let accumulated_exceptions ← (( do (GetAccumulatedFPExceptions ()) ) : SailM (BitVec 8) )
      let accumulated_exceptions : (BitVec 8) := (BitVec.update accumulated_exceptions cumul (Bit 1#1))
      if ((← (__IMPDEF_boolean "Support trapping of floating-point exceptions")) : Bool)
      then
        (do
          if ((← (UsingAArch32 ())) : Bool)
          then (AArch32_FPTrappedException accumulated_exceptions)
          else
            (do
              let is_ase ← (( do (IsASEInstruction ()) ) : SailM Bool )
              (AArch64_FPTrappedException is_ase accumulated_exceptions)))
      else (pure (SetAccumulatedFPExceptions accumulated_exceptions)))
  else
  (do
  if ((← (UsingAArch32 ())) : Bool)
  then (FPSCR_write (Mk_FPSCR_Type (Sail.BitVec.updateSubrange (← (FPSCR_read__1 ())) cumul cumul 1#1)))
  else writeReg FPSR (BitVec.update (← readReg FPSR) cumul (Bit 1#1)))

/-- Type quantifiers: N : Nat, List.elem N [16, 32, 64] -/
def FPZero (sign : (BitVec 1)) (N : Nat) : SailM (BitVec N) := do
  sail_assert ((N == 16) || ((N == 32) || (N == 64))) "src/v8_base.sail:15627.38-15627.39"
  let E :=
    if ((N == 16) : Bool)
    then 5
    else
    (if ((N == 32) : Bool)
    then 8
    else 11)
  let F := (N -i (E +i 1))
  let exp : (BitVec E) := (Zeros (n := E))
  let frac : (BitVec F) := (Zeros (n := F))
  (pure ((sign +++ exp) +++ frac))

def HaveAltFP (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_AFP)

/-- Type quantifiers: N : Nat, k_fpexc : Bool, k_isbfloat16 : Bool, List.elem N [16, 32, 64] -/
def FPRoundBase__1 (op : real) (fpcr : (BitVec 64)) (rounding : FPRounding) (isbfloat16 : Bool) (fpexc : Bool) (N : Nat) : SailM (BitVec N) := SailME.run do
  sail_assert ((N == 16) || ((N == 32) || (N == 64))) "src/v8_base.sail:15647.38-15647.39"
  sail_assert (bne op (div_real (to_real 0) (to_real 1))) "src/v8_base.sail:15648.20-15648.21"
  sail_assert (bne rounding FPRounding_TIEAWAY) "src/v8_base.sail:15649.41-15649.42"
  let result ← (( do (undefined_bitvector N) ) : SailME (BitVec N) (BitVec N) )
  let minimum_exp ← (( do (undefined_int ()) ) : SailME (BitVec N) Int )
  let F : Nat := 7
  let E : Nat := 5
  let (E, F, minimum_exp) : (Int × Int × Int) :=
    if ((N == 16) : Bool)
    then
      (let minimum_exp : Int := (Neg.neg 14)
      let E : Nat := 5
      let F : Nat := 10
      (E, F, minimum_exp))
    else
      (let (E, F, minimum_exp) : (Int × Int × Int) :=
        if (((N == 32) && isbfloat16) : Bool)
        then
          (let minimum_exp : Int := (Neg.neg 126)
          let E : Nat := 8
          let F : Nat := 7
          (E, F, minimum_exp))
        else
          (let (E, F, minimum_exp) : (Int × Int × Int) :=
            if ((N == 32) : Bool)
            then
              (let minimum_exp : Int := (Neg.neg 126)
              let E : Nat := 8
              let F : Nat := 23
              (E, F, minimum_exp))
            else
              (let minimum_exp : Int := (Neg.neg 1022)
              let E : Nat := 11
              let F : Nat := 52
              (E, F, minimum_exp))
          (E, F, minimum_exp))
      (E, F, minimum_exp))
  let minimum_exp := minimum_exp
  let F := F
  let E := E
  let sign ← (( do (undefined_bitvector 1) ) : SailME (BitVec N) (BitVec 1) )
  let mantissa ← (( do (undefined_real ()) ) : SailME (BitVec N) real )
  let (mantissa, sign) : (real × (BitVec 1)) :=
    if ((lt_real op (div_real (to_real 0) (to_real 1))) : Bool)
    then
      (let sign : (BitVec 1) := 1#1
      let mantissa : real := (neg_real op)
      (mantissa, sign))
    else
      (let sign : (BitVec 1) := 0#1
      let mantissa : real := op
      (mantissa, sign))
  let exponent : Int := 0
  let (exponent, mantissa) ← (( do
    let mut loop_vars := (exponent, mantissa)
    while (λ (exponent, mantissa) => (lt_real mantissa (div_real (to_real 1) (to_real 1)))) loop_vars do
      let (exponent, mantissa) := loop_vars
      loop_vars :=
        (let mantissa : real := (mult_real mantissa (div_real (to_real 2) (to_real 1)))
        let exponent : Int := (exponent -i 1)
        (exponent, mantissa) : (Int × real))
    (pure loop_vars) ) : SailME (BitVec N) (Int × real) )
  let (exponent, mantissa) ← (( do
    let mut loop_vars_1 := (exponent, mantissa)
    while (λ (exponent, mantissa) => (gteq_real mantissa (div_real (to_real 2) (to_real 1)))) loop_vars_1 do
      let (exponent, mantissa) := loop_vars_1
      loop_vars_1 :=
        (let mantissa : real := (div_real mantissa (div_real (to_real 2) (to_real 1)))
        let exponent : Int := (exponent +i 1)
        (exponent, mantissa) : (Int × real))
    (pure loop_vars_1) ) : SailME (BitVec N) (Int × real) )
  let exponent := exponent
  let altfp ← (( do (pure ((←((HaveAltFP ()) <&&> (do (pure (! (← (UsingAArch32 ()))))))) && ((_get_FPCRType_AH fpcr) == 1#1))) ) : SailME (BitVec N) Bool )
  if ((((! altfp) && ((((_get_FPCRType_FZ fpcr) == 1#1) && (N != 16)) || (((_get_FPCRType_FZ16 fpcr) == 1#1) && (N == 16)))) && (exponent <b minimum_exp)) : Bool)
  then
    (do
      let _ ← (( do
        if ((← (UsingAArch32 ())) : Bool)
        then (FPSCR_write (_update_FPSCR_Type_UFC (← (FPSCR_read__1 ())) 1#1))
        else
          (do
            if (fpexc : Bool)
            then writeReg FPSR (Sail.BitVec.updateSubrange (← readReg FPSR) 3 3 1#1)
            else (pure ())) ) : SailME (BitVec N) Unit )
      (FPZero sign N))
  else
    (do
      let biased_exp_unconstrained : Int := ((exponent -i minimum_exp) +i 1)
      let int_mant_unconstrained : Int := (round_down (mult_real mantissa (real_power (div_real (to_real 2) (to_real 1)) F)))
      let error_unconstrained : real := (sub_real (mult_real mantissa (real_power (div_real (to_real 2) (to_real 1)) F)) (to_real int_mant_unconstrained))
      let biased_exp : Int := (Max.max ((exponent -i minimum_exp) +i 1) 0)
      let mantissa : real :=
        if ((biased_exp == 0) : Bool)
        then (div_real mantissa (real_power (div_real (to_real 2) (to_real 1)) (minimum_exp -i exponent)))
        else mantissa
      let mantissa := mantissa
      let int_mant : Int := (round_down (mult_real mantissa (real_power (div_real (to_real 2) (to_real 1)) F)))
      let error : real := (sub_real (mult_real mantissa (real_power (div_real (to_real 2) (to_real 1)) F)) (to_real int_mant))
      let trapped_UF ← (( do ((pure ((_get_FPCRType_UFE fpcr) == 1#1)) <&&> (do ((pure (! (← (InStreamingMode ())))) <||> (do (IsFullA64Enabled ()))))) ) : SailME (BitVec N) Bool )
      let _ ← (( do
        if ((((! altfp) && (biased_exp == 0)) && ((bne error (div_real (to_real 0) (to_real 1))) || trapped_UF)) : Bool)
        then
          (do
            if (fpexc : Bool)
            then (FPProcessException FPExc_Underflow fpcr)
            else (pure ()))
        else (pure ()) ) : SailME (BitVec N) Unit )
      let round_up_unconstrained ← (( do (undefined_bool ()) ) : SailME (BitVec N) Bool )
      let round_up ← (( do (undefined_bool ()) ) : SailME (BitVec N) Bool )
      let overflow_to_inf ← (( do (undefined_bool ()) ) : SailME (BitVec N) Bool )
      let (overflow_to_inf, round_up) ← (( do
        if (altfp : Bool)
        then
          (do
            let (overflow_to_inf, round_up, round_up_unconstrained) : (Bool × Bool × Bool) :=
              match rounding with
              | .FPRounding_TIEEVEN =>
                (let round_up_unconstrained : Bool := ((gt_real error_unconstrained (div_real (to_real 1) (to_real 2))) || ((eq_real error_unconstrained (div_real (to_real 1) (to_real 2))) && ((BitVec.join1 [(integer_access int_mant_unconstrained 0)]) == 1#1)))
                let round_up : Bool := ((gt_real error (div_real (to_real 1) (to_real 2))) || ((eq_real error (div_real (to_real 1) (to_real 2))) && ((BitVec.join1 [(integer_access int_mant 0)]) == 1#1)))
                let overflow_to_inf : Bool := true
                (overflow_to_inf, round_up, round_up_unconstrained))
              | .FPRounding_POSINF =>
                (let round_up_unconstrained : Bool := ((bne error_unconstrained (div_real (to_real 0) (to_real 1))) && (sign == 0#1))
                let round_up : Bool := ((bne error (div_real (to_real 0) (to_real 1))) && (sign == 0#1))
                let overflow_to_inf : Bool := (sign == 0#1)
                (overflow_to_inf, round_up, round_up_unconstrained))
              | .FPRounding_NEGINF =>
                (let round_up_unconstrained : Bool := ((bne error_unconstrained (div_real (to_real 0) (to_real 1))) && (sign == 1#1))
                let round_up : Bool := ((bne error (div_real (to_real 0) (to_real 1))) && (sign == 1#1))
                let overflow_to_inf : Bool := (sign == 1#1)
                (overflow_to_inf, round_up, round_up_unconstrained))
              | .FPRounding_ZERO =>
                (let round_up_unconstrained : Bool := false
                let round_up : Bool := false
                let overflow_to_inf : Bool := false
                (overflow_to_inf, round_up, round_up_unconstrained))
              | .FPRounding_ODD =>
                (let round_up_unconstrained : Bool := false
                let round_up : Bool := false
                let overflow_to_inf : Bool := false
                (overflow_to_inf, round_up, round_up_unconstrained))
              | _ => (overflow_to_inf, round_up, round_up_unconstrained)
            let (biased_exp_unconstrained, int_mant_unconstrained) : (Int × Int) :=
              if (round_up_unconstrained : Bool)
              then
                (let int_mant_unconstrained : Int := (int_mant_unconstrained +i 1)
                let (biased_exp_unconstrained, int_mant_unconstrained) : (Int × Int) :=
                  if ((int_mant_unconstrained == (2 ^i (F +i 1))) : Bool)
                  then
                    (let biased_exp_unconstrained : Int := (biased_exp_unconstrained +i 1)
                    let int_mant_unconstrained : Int := (fdiv_int int_mant_unconstrained 2)
                    (biased_exp_unconstrained, int_mant_unconstrained))
                  else (biased_exp_unconstrained, int_mant_unconstrained)
                (biased_exp_unconstrained, int_mant_unconstrained))
              else (biased_exp_unconstrained, int_mant_unconstrained)
            let int_mant_unconstrained := int_mant_unconstrained
            let biased_exp_unconstrained := biased_exp_unconstrained
            let _ ← (( do
              if (((biased_exp_unconstrained <b 1) && (int_mant_unconstrained != 0)) : Bool)
              then
                (do
                  if (((((_get_FPCRType_FZ fpcr) == 1#1) && (N != 16)) || (((_get_FPCRType_FZ16 fpcr) == 1#1) && (N == 16))) : Bool)
                  then
                    SailME.throw (← (do
                        let _ ← (( do
                          if (fpexc : Bool)
                          then
                            (do
                              writeReg FPSR (Sail.BitVec.updateSubrange (← readReg FPSR) 3 3 1#1)
                              (FPProcessException FPExc_Inexact fpcr))
                          else (pure ()) ) : SailME (BitVec N) Unit )
                        (FPZero sign N)))
                  else
                  (do
                  if (((bne error (div_real (to_real 0) (to_real 1))) || trapped_UF) : Bool)
                  then
                    (do
                      if (fpexc : Bool)
                      then (FPProcessException FPExc_Underflow fpcr)
                      else (pure ()))
                  else (pure ())))
              else (pure ()) ) : SailME (BitVec N) Unit )
            (pure (overflow_to_inf, round_up)))
        else
          (let (overflow_to_inf, round_up) : (Bool × Bool) :=
            match rounding with
            | .FPRounding_TIEEVEN =>
              (let round_up : Bool := ((gt_real error (div_real (to_real 1) (to_real 2))) || ((eq_real error (div_real (to_real 1) (to_real 2))) && ((BitVec.join1 [(integer_access int_mant 0)]) == 1#1)))
              let overflow_to_inf : Bool := true
              (overflow_to_inf, round_up))
            | .FPRounding_POSINF =>
              (let round_up : Bool := ((bne error (div_real (to_real 0) (to_real 1))) && (sign == 0#1))
              let overflow_to_inf : Bool := (sign == 0#1)
              (overflow_to_inf, round_up))
            | .FPRounding_NEGINF =>
              (let round_up : Bool := ((bne error (div_real (to_real 0) (to_real 1))) && (sign == 1#1))
              let overflow_to_inf : Bool := (sign == 1#1)
              (overflow_to_inf, round_up))
            | .FPRounding_ZERO =>
              (let round_up : Bool := false
              let overflow_to_inf : Bool := false
              (overflow_to_inf, round_up))
            | .FPRounding_ODD =>
              (let round_up : Bool := false
              let overflow_to_inf : Bool := false
              (overflow_to_inf, round_up))
            | _ => (overflow_to_inf, round_up)
          (pure (overflow_to_inf, round_up))) ) : SailME (BitVec N) (Bool × Bool) )
      let (biased_exp, int_mant) : (Int × Int) :=
        if (round_up : Bool)
        then
          (let int_mant : Int := (int_mant +i 1)
          let biased_exp : Int :=
            if ((int_mant == (2 ^i F)) : Bool)
            then 1
            else biased_exp
          let (biased_exp, int_mant) : (Int × Int) :=
            if ((int_mant == (2 ^i (F +i 1))) : Bool)
            then
              (let biased_exp : Int := (biased_exp +i 1)
              let int_mant : Int := (fdiv_int int_mant 2)
              (biased_exp, int_mant))
            else (biased_exp, int_mant)
          (biased_exp, int_mant))
        else (biased_exp, int_mant)
      let biased_exp := biased_exp
      let int_mant : Int :=
        if (((bne error (div_real (to_real 0) (to_real 1))) && (BEq.beq rounding FPRounding_ODD)) : Bool)
        then (integer_update_subrange int_mant 0 0 1#1)
        else int_mant
      let int_mant := int_mant
      let (error, result) ← (( do
        if (((N != 16) || ((_get_FPCRType_AHP fpcr) == 0#1)) : Bool)
        then
          (do
            let (error, result) ← (( do
              if ((biased_exp ≥b ((2 ^i E) -i 1)) : Bool)
              then
                (do
                  let result ← do
                    if (overflow_to_inf : Bool)
                    then (FPInfinity sign N)
                    else (FPMaxNormal sign N)
                  let _ ← (( do
                    if (fpexc : Bool)
                    then (FPProcessException FPExc_Overflow fpcr)
                    else (pure ()) ) : SailME (BitVec N) Unit )
                  let error : real := (div_real (to_real 1) (to_real 1))
                  (pure (error, result)))
              else
                (do
                  sail_assert ((N -i ((E +i F) +i 1)) ≥b 0) "src/v8_base.sail:15829.54-15829.55"
                  let result : (BitVec N) := (((sign +++ (integer_subrange biased_exp (E -i 1) 0)) +++ (integer_subrange int_mant (F -i 1) 0)) +++ (Zeros (n := (N -i ((E +i F) +i 1)))))
                  (pure (error, result))) ) : SailME (BitVec N) (real × (BitVec N)) )
            (pure (error, result)))
        else
          (do
            let (error, result) ← (( do
              if ((biased_exp ≥b (2 ^i E)) : Bool)
              then
                (do
                  let result : (BitVec N) := (sign +++ (Ones (n := (N -i 1))))
                  let _ ← (( do
                    if (fpexc : Bool)
                    then (FPProcessException FPExc_InvalidOp fpcr)
                    else (pure ()) ) : SailME (BitVec N) Unit )
                  let error : real := (div_real (to_real 0) (to_real 1))
                  (pure (error, result)))
              else
                (do
                  sail_assert ((N -i ((E +i F) +i 1)) ≥b 0) "src/v8_base.sail:15840.54-15840.55"
                  let result : (BitVec N) := (((sign +++ (integer_subrange biased_exp (E -i 1) 0)) +++ (integer_subrange int_mant (F -i 1) 0)) +++ (Zeros (n := (N -i ((E +i F) +i 1)))))
                  (pure (error, result))) ) : SailME (BitVec N) (real × (BitVec N)) )
            (pure (error, result))) ) : SailME (BitVec N) (real × (BitVec N)) )
      let _ ← (( do
        if ((bne error (div_real (to_real 0) (to_real 1))) : Bool)
        then
          (do
            if (fpexc : Bool)
            then (FPProcessException FPExc_Inexact fpcr)
            else (pure ()))
        else (pure ()) ) : SailME (BitVec N) Unit )
      (pure result))

/-- Type quantifiers: N : Nat, k_fpexc : Bool, List.elem N [16, 32, 64] -/
def FPRound__2 (op : real) (fpcr_in : (BitVec 64)) (rounding : FPRounding) (fpexc : Bool) (N : Nat) : SailM (BitVec N) := do
  let fpcr : FPCRType := fpcr_in
  let fpcr : FPCRType := (Sail.BitVec.updateSubrange fpcr 26 26 0#1)
  let isbfloat16 : Bool := false
  (FPRoundBase__1 op fpcr rounding isbfloat16 fpexc N)

/-- Type quantifiers: N : Nat, List.elem N [16, 32, 64] -/
def FPRound__1 (op : real) (fpcr_in : (BitVec 64)) (rounding : FPRounding) (N : Nat) : SailM (BitVec N) := do
  let fpexc : Bool := true
  (FPRound__2 op fpcr_in rounding fpexc N)

/-- Type quantifiers: k_M : Nat, N : Nat, fbits : Int, k_is_unsigned : Bool, List.elem N [16, 32, 64] ∧ List.elem k_M [16, 32, 64] -/
def FixedToFP (op : (BitVec k_M)) (fbits : Int) (is_unsigned : Bool) (fpcr : (BitVec 64)) (rounding : FPRounding) (N : Nat) : SailM (BitVec N) := do
  sail_assert ((N == 16) || ((N == 32) || (N == 64))) "src/v8_base.sail:15912.38-15912.39"
  sail_assert (((Sail.BitVec.length op) == 16) || (((Sail.BitVec.length op) == 32) || ((Sail.BitVec.length op) == 64))) "src/v8_base.sail:15913.41-15913.42"
  let result ← (( do (undefined_bitvector N) ) : SailM (BitVec N) )
  sail_assert (fbits ≥b 0) "src/v8_base.sail:15915.21-15915.22"
  sail_assert (bne rounding FPRounding_ODD) "src/v8_base.sail:15916.37-15916.38"
  let int_operand ← do (asl_Int op is_unsigned)
  let real_operand : real := (div_real (to_real int_operand) (real_power (div_real (to_real 2) (to_real 1)) fbits))
  if ((eq_real real_operand (div_real (to_real 0) (to_real 1))) : Bool)
  then (do (FPZero 0#1 N))
  else (do (FPRound__1 real_operand fpcr rounding N))

/-- Type quantifiers: k_N : Nat, k_fpexc : Bool, k_isbfloat16 : Bool, List.elem k_N [16, 32, 64] -/
def FPUnpackBase__1 (fpval : (BitVec k_N)) (fpcr_in : (BitVec 64)) (fpexc : Bool) (isbfloat16 : Bool) : SailM (FPType × (BitVec 1) × real) := do
  let exp16 ← (( do (undefined_bitvector 5) ) : SailM (BitVec 5) )
  let exp64 ← (( do (undefined_bitvector 11) ) : SailM (BitVec 11) )
  let frac16 ← (( do (undefined_bitvector 10) ) : SailM (BitVec 10) )
  let frac64 ← (( do (undefined_bitvector 52) ) : SailM (BitVec 52) )
  sail_assert (((Sail.BitVec.length fpval) == 16) || (((Sail.BitVec.length fpval) == 32) || ((Sail.BitVec.length fpval) == 64))) "src/v8_base.sail:15949.41-15949.42"
  let fpcr : FPCRType := fpcr_in
  let altfp ← (( do ((HaveAltFP ()) <&&> (do (pure (! (← (UsingAArch32 ())))))) ) : SailM Bool )
  let fiz : Bool := (altfp && ((_get_FPCRType_FIZ fpcr) == 1#1))
  let fz : Bool := (((_get_FPCRType_FZ fpcr) == 1#1) && (! (altfp && ((_get_FPCRType_AH fpcr) == 1#1))))
  let value_name ← (( do (undefined_real ()) ) : SailM real )
  let sign ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
  let fptype ← (( do (undefined_FPType ()) ) : SailM FPType )
  let (fptype, sign, value_name) ← (( do
    if ((((Sail.BitVec.length fpval) == 16) && (! isbfloat16)) : Bool)
    then
      (let sign : (BitVec 1) := (BitVec.join1 [(BitVec.access fpval 15)])
      let exp16 : (BitVec 5) := (Sail.BitVec.extractLsb fpval 14 10)
      let frac16 : (BitVec 10) := (Sail.BitVec.extractLsb fpval 9 0)
      let (fptype, value_name) : (FPType × real) :=
        if ((IsZero exp16) : Bool)
        then
          (let (fptype, value_name) : (FPType × real) :=
            if (((IsZero frac16) || ((_get_FPCRType_FZ16 fpcr) == 1#1)) : Bool)
            then
              (let fptype : FPType := FPType_Zero
              let value_name : real := (div_real (to_real 0) (to_real 1))
              (fptype, value_name))
            else
              (let fptype : FPType := FPType_Denormal
              let value_name : real := (mult_real (real_power (div_real (to_real 2) (to_real 1)) (Neg.neg 14)) (mult_real (to_real (BitVec.toNat frac16)) (real_power (div_real (to_real 2) (to_real 1)) (Neg.neg 10))))
              (fptype, value_name))
          (fptype, value_name))
        else
          (let (fptype, value_name) : (FPType × real) :=
            if (((IsOnes exp16) && ((_get_FPCRType_AHP fpcr) == 0#1)) : Bool)
            then
              (let (fptype, value_name) : (FPType × real) :=
                if ((IsZero frac16) : Bool)
                then
                  (let fptype : FPType := FPType_Infinity
                  let value_name : real := (real_power (div_real (to_real 2) (to_real 1)) 1000000)
                  (fptype, value_name))
                else
                  (let fptype : FPType :=
                    if (((BitVec.join1 [(BitVec.access frac16 9)]) == 1#1) : Bool)
                    then FPType_QNaN
                    else FPType_SNaN
                  let value_name : real := (div_real (to_real 0) (to_real 1))
                  (fptype, value_name))
              (fptype, value_name))
            else
              (let fptype : FPType := FPType_Nonzero
              let value_name : real := (mult_real (real_power (div_real (to_real 2) (to_real 1)) ((BitVec.toNat exp16) -i 15)) (add_real (div_real (to_real 1) (to_real 1)) (mult_real (to_real (BitVec.toNat frac16)) (real_power (div_real (to_real 2) (to_real 1)) (Neg.neg 10)))))
              (fptype, value_name))
          (fptype, value_name))
      (pure (fptype, sign, value_name)))
    else
      (do
        let (fptype, sign, value_name) ← (( do
          if ((((Sail.BitVec.length fpval) == 32) || isbfloat16) : Bool)
          then
            (do
              let exp32 ← (( do (undefined_bitvector 8) ) : SailM (BitVec 8) )
              let frac32 ← (( do (undefined_bitvector 23) ) : SailM (BitVec 23) )
              let (exp32, frac32, sign) : ((BitVec 8) × (BitVec 23) × (BitVec 1)) :=
                if (isbfloat16 : Bool)
                then
                  (let sign : (BitVec 1) := (BitVec.join1 [(BitVec.access fpval 15)])
                  let exp32 : (BitVec 8) := (Sail.BitVec.extractLsb fpval 14 7)
                  let frac32 : (BitVec 23) := ((Sail.BitVec.extractLsb fpval 6 0) +++ (Zeros (n := 16)))
                  (exp32, frac32, sign))
                else
                  (let sign : (BitVec 1) := (BitVec.join1 [(BitVec.access fpval 31)])
                  let exp32 : (BitVec 8) := (Sail.BitVec.extractLsb fpval 30 23)
                  let frac32 : (BitVec 23) := (Sail.BitVec.extractLsb fpval 22 0)
                  (exp32, frac32, sign))
              let (fptype, value_name) ← (( do
                if ((IsZero exp32) : Bool)
                then
                  (do
                    let (fptype, value_name) ← (( do
                      if ((IsZero frac32) : Bool)
                      then
                        (let fptype : FPType := FPType_Zero
                        let value_name : real := (div_real (to_real 0) (to_real 1))
                        (pure (fptype, value_name)))
                      else
                        (do
                          let (fptype, value_name) ← (( do
                            if ((fz || fiz) : Bool)
                            then
                              (do
                                let fptype : FPType := FPType_Zero
                                let value_name : real := (div_real (to_real 0) (to_real 1))
                                let _ ← (( do
                                  if (fz : Bool)
                                  then
                                    (do
                                      if (fpexc : Bool)
                                      then (FPProcessException FPExc_InputDenorm fpcr)
                                      else (pure ()))
                                  else (pure ()) ) : SailM Unit )
                                (pure (fptype, value_name)))
                            else
                              (let fptype : FPType := FPType_Denormal
                              let value_name : real := (mult_real (real_power (div_real (to_real 2) (to_real 1)) (Neg.neg 126)) (mult_real (to_real (BitVec.toNat frac32)) (real_power (div_real (to_real 2) (to_real 1)) (Neg.neg 23))))
                              (pure (fptype, value_name))) ) : SailM (FPType × real) )
                          (pure (fptype, value_name))) ) : SailM (FPType × real) )
                    (pure (fptype, value_name)))
                else
                  (let (fptype, value_name) : (FPType × real) :=
                    if ((IsOnes exp32) : Bool)
                    then
                      (let (fptype, value_name) : (FPType × real) :=
                        if ((IsZero frac32) : Bool)
                        then
                          (let fptype : FPType := FPType_Infinity
                          let value_name : real := (real_power (div_real (to_real 2) (to_real 1)) 1000000)
                          (fptype, value_name))
                        else
                          (let fptype : FPType :=
                            if (((BitVec.join1 [(BitVec.access frac32 22)]) == 1#1) : Bool)
                            then FPType_QNaN
                            else FPType_SNaN
                          let value_name : real := (div_real (to_real 0) (to_real 1))
                          (fptype, value_name))
                      (fptype, value_name))
                    else
                      (let fptype : FPType := FPType_Nonzero
                      let value_name : real := (mult_real (real_power (div_real (to_real 2) (to_real 1)) ((BitVec.toNat exp32) -i 127)) (add_real (div_real (to_real 1) (to_real 1)) (mult_real (to_real (BitVec.toNat frac32)) (real_power (div_real (to_real 2) (to_real 1)) (Neg.neg 23)))))
                      (fptype, value_name))
                  (pure (fptype, value_name))) ) : SailM (FPType × real) )
              (pure (fptype, sign, value_name)))
          else
            (do
              let sign : (BitVec 1) := (BitVec.join1 [(BitVec.access fpval 63)])
              let exp64 : (BitVec 11) := (Sail.BitVec.extractLsb fpval 62 52)
              let frac64 : (BitVec 52) := (Sail.BitVec.extractLsb fpval 51 0)
              let (fptype, value_name) ← (( do
                if ((IsZero exp64) : Bool)
                then
                  (do
                    let (fptype, value_name) ← (( do
                      if ((IsZero frac64) : Bool)
                      then
                        (let fptype : FPType := FPType_Zero
                        let value_name : real := (div_real (to_real 0) (to_real 1))
                        (pure (fptype, value_name)))
                      else
                        (do
                          let (fptype, value_name) ← (( do
                            if ((fz || fiz) : Bool)
                            then
                              (do
                                let fptype : FPType := FPType_Zero
                                let value_name : real := (div_real (to_real 0) (to_real 1))
                                let _ ← (( do
                                  if (fz : Bool)
                                  then
                                    (do
                                      if (fpexc : Bool)
                                      then (FPProcessException FPExc_InputDenorm fpcr)
                                      else (pure ()))
                                  else (pure ()) ) : SailM Unit )
                                (pure (fptype, value_name)))
                            else
                              (let fptype : FPType := FPType_Denormal
                              let value_name : real := (mult_real (real_power (div_real (to_real 2) (to_real 1)) (Neg.neg 1022)) (mult_real (to_real (BitVec.toNat frac64)) (real_power (div_real (to_real 2) (to_real 1)) (Neg.neg 52))))
                              (pure (fptype, value_name))) ) : SailM (FPType × real) )
                          (pure (fptype, value_name))) ) : SailM (FPType × real) )
                    (pure (fptype, value_name)))
                else
                  (let (fptype, value_name) : (FPType × real) :=
                    if ((IsOnes exp64) : Bool)
                    then
                      (let (fptype, value_name) : (FPType × real) :=
                        if ((IsZero frac64) : Bool)
                        then
                          (let fptype : FPType := FPType_Infinity
                          let value_name : real := (real_power (div_real (to_real 2) (to_real 1)) 1000000)
                          (fptype, value_name))
                        else
                          (let fptype : FPType :=
                            if (((BitVec.join1 [(BitVec.access frac64 51)]) == 1#1) : Bool)
                            then FPType_QNaN
                            else FPType_SNaN
                          let value_name : real := (div_real (to_real 0) (to_real 1))
                          (fptype, value_name))
                      (fptype, value_name))
                    else
                      (let fptype : FPType := FPType_Nonzero
                      let value_name : real := (mult_real (real_power (div_real (to_real 2) (to_real 1)) ((BitVec.toNat exp64) -i 1023)) (add_real (div_real (to_real 1) (to_real 1)) (mult_real (to_real (BitVec.toNat frac64)) (real_power (div_real (to_real 2) (to_real 1)) (Neg.neg 52)))))
                      (fptype, value_name))
                  (pure (fptype, value_name))) ) : SailM (FPType × real) )
              (pure (fptype, sign, value_name))) ) : SailM (FPType × (BitVec 1) × real) )
        (pure (fptype, sign, value_name))) ) : SailM (FPType × (BitVec 1) × real) )
  let value_name : real :=
    if ((sign == 1#1) : Bool)
    then (neg_real value_name)
    else value_name
  let value_name := value_name
  (pure (fptype, sign, value_name))

/-- Type quantifiers: k_N : Nat, k_fpexc : Bool, List.elem k_N [16, 32, 64] -/
def FPUnpackBase (fpval : (BitVec k_N)) (fpcr : (BitVec 64)) (fpexc : Bool) : SailM (FPType × (BitVec 1) × real) := do
  let fp_type ← (( do (undefined_FPType ()) ) : SailM FPType )
  let sign ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
  let value_name ← (( do (undefined_real ()) ) : SailM real )
  let isbfloat16 : Bool := false
  let (fp_type, sign, value_name) ← (( do
    let (tup__0, tup__1, tup__2) ← do (FPUnpackBase__1 fpval fpcr fpexc isbfloat16)
    let fp_type : FPType := tup__0
    let sign : (BitVec 1) := tup__1
    let value_name : real := tup__2
    (pure (fp_type, sign, value_name)) ) : SailM (FPType × (BitVec 1) × real) )
  (pure (fp_type, sign, value_name))

/-- Type quantifiers: k_N : Nat, k_fpexc : Bool, List.elem k_N [16, 32, 64] -/
def FPUnpack__1 (fpval : (BitVec k_N)) (fpcr_in : (BitVec 64)) (fpexc : Bool) : SailM (FPType × (BitVec 1) × real) := do
  let fp_type ← (( do (undefined_FPType ()) ) : SailM FPType )
  let sign ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
  let value_name ← (( do (undefined_real ()) ) : SailM real )
  let fpcr : FPCRType := fpcr_in
  let fpcr : FPCRType := (Sail.BitVec.updateSubrange fpcr 26 26 0#1)
  let (fp_type, sign, value_name) ← (( do
    let (tup__0, tup__1, tup__2) ← do (FPUnpackBase fpval fpcr fpexc)
    let fp_type : FPType := tup__0
    let sign : (BitVec 1) := tup__1
    let value_name : real := tup__2
    (pure (fp_type, sign, value_name)) ) : SailM (FPType × (BitVec 1) × real) )
  (pure (fp_type, sign, value_name))

def IsMerging (fpcr : (BitVec 64)) : SailM Bool := do
  let nep ← (( do
    if ((←(((HaveSME ()) <&&> (do
         (pure ((← readReg PSTATE).SM == 1#1)))) <&&> (do
         (pure (! (← (IsFullA64Enabled ()))))))) : Bool)
    then (pure 0#1)
    else (pure (_get_FPCRType_NEP fpcr)) ) : SailM (BitVec 1) )
  (pure ((←((HaveAltFP ()) <&&> (do (pure (! (← (UsingAArch32 ()))))))) && (nep == 1#1)))

/-- Type quantifiers: M : Nat, k_N : Nat, fbits : Int, k_is_unsigned : Bool, List.elem k_N [16, 32, 64] ∧ List.elem M [16, 32, 64] -/
def FPToFixed (op : (BitVec k_N)) (fbits : Int) (is_unsigned : Bool) (fpcr : (BitVec 64)) (rounding : FPRounding) (M : Nat) : SailM (BitVec M) := do
  let fptype ← (( do (undefined_FPType ()) ) : SailM FPType )
  let overflow ← (( do (undefined_bool ()) ) : SailM Bool )
  let result ← (( do (undefined_bitvector M) ) : SailM (BitVec M) )
  let sign ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
  let value_name ← (( do (undefined_real ()) ) : SailM real )
  sail_assert (((Sail.BitVec.length op) == 16) || (((Sail.BitVec.length op) == 32) || ((Sail.BitVec.length op) == 64))) "src/v8_base.sail:17844.41-17844.42"
  sail_assert ((M == 16) || ((M == 32) || (M == 64))) "src/v8_base.sail:17845.38-17845.39"
  sail_assert (fbits ≥b 0) "src/v8_base.sail:17846.21-17846.22"
  sail_assert (bne rounding FPRounding_ODD) "src/v8_base.sail:17847.37-17847.38"
  let altfp ← (( do (pure ((←((HaveAltFP ()) <&&> (do (pure (! (← (UsingAArch32 ()))))))) && ((_get_FPCRType_AH fpcr) == 1#1))) ) : SailM Bool )
  let fpexc : Bool := (! altfp)
  let (fptype, value_name) ← (( do
    let (tup__0, tup__1, tup__2) ← do (FPUnpack__1 op fpcr fpexc)
    let fptype : FPType := tup__0
    let sign : (BitVec 1) := tup__1
    let value_name : real := tup__2
    (pure (fptype, value_name)) ) : SailM (FPType × real) )
  let _ ← (( do
    if (((BEq.beq fptype FPType_SNaN) || (BEq.beq fptype FPType_QNaN)) : Bool)
    then (FPProcessException FPExc_InvalidOp fpcr)
    else (pure ()) ) : SailM Unit )
  let value_name : real := (mult_real value_name (real_power (div_real (to_real 2) (to_real 1)) fbits))
  let int_result : Int := (round_down value_name)
  let error : real := (sub_real value_name (to_real int_result))
  let round_up ← (( do (undefined_bool ()) ) : SailM Bool )
  let round_up : Bool :=
    match rounding with
    | .FPRounding_TIEEVEN => ((gt_real error (div_real (to_real 1) (to_real 2))) || ((eq_real error (div_real (to_real 1) (to_real 2))) && ((BitVec.join1 [(integer_access int_result 0)]) == 1#1)))
    | .FPRounding_POSINF => (bne error (div_real (to_real 0) (to_real 1)))
    | .FPRounding_NEGINF => false
    | .FPRounding_ZERO => ((bne error (div_real (to_real 0) (to_real 1))) && (int_result <b 0))
    | .FPRounding_TIEAWAY => ((gt_real error (div_real (to_real 1) (to_real 2))) || ((eq_real error (div_real (to_real 1) (to_real 2))) && (int_result ≥b 0)))
    | _ => round_up
  let int_result : Int :=
    if (round_up : Bool)
    then (int_result +i 1)
    else int_result
  let int_result := int_result
  let (overflow, result) ← (( do
    let (tup__0, tup__1) ← do (SatQ int_result M is_unsigned)
    let result : (BitVec M) := tup__0
    let overflow : Bool := tup__1
    (pure (overflow, result)) ) : SailM (Bool × (BitVec M)) )
  let _ ← (( do
    if (overflow : Bool)
    then (FPProcessException FPExc_InvalidOp fpcr)
    else
    (do
    if ((bne error (div_real (to_real 0) (to_real 1))) : Bool)
    then (FPProcessException FPExc_Inexact fpcr)
    else (pure ())) ) : SailM Unit )
  (pure result)

/-- Type quantifiers: k_Is64 : Bool, k_M : Nat, N : Nat, k_M = 64 ∧ N = 32 -/
def FPToFixedJS (op : (BitVec k_M)) (fpcr : (BitVec 64)) (Is64 : Bool) (N : Nat) : SailM ((BitVec N) × (BitVec 1)) := do
  let fptype ← (( do (undefined_FPType ()) ) : SailM FPType )
  let sign ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
  let value_name ← (( do (undefined_real ()) ) : SailM real )
  sail_assert (((Sail.BitVec.length op) == 64) && (N == 32)) "src/v8_base.sail:17897.29-17897.30"
  let fpexc_idenorm ← (( do (pure (! ((←((HaveAltFP ()) <&&> (do (pure (! (← (UsingAArch32 ()))))))) && ((_get_FPCRType_AH fpcr) == 1#1)))) ) : SailM Bool )
  let (fptype, sign, value_name) ← (( do
    let (tup__0, tup__1, tup__2) ← do (FPUnpack__1 op fpcr fpexc_idenorm)
    let fptype : FPType := tup__0
    let sign : (BitVec 1) := tup__1
    let value_name : real := tup__2
    (pure (fptype, sign, value_name)) ) : SailM (FPType × (BitVec 1) × real) )
  let z : (BitVec 1) := 1#1
  let z ← (( do
    if (((BEq.beq fptype FPType_SNaN) || (BEq.beq fptype FPType_QNaN)) : Bool)
    then
      (do
        (FPProcessException FPExc_InvalidOp fpcr)
        (pure 0#1))
    else (pure z) ) : SailM (BitVec 1) )
  let int_result : Int := (round_down value_name)
  let error : real := (sub_real value_name (to_real int_result))
  let round_it_up : Bool := ((bne error (div_real (to_real 0) (to_real 1))) && (int_result <b 0))
  let int_result : Int :=
    if (round_it_up : Bool)
    then (int_result +i 1)
    else int_result
  let int_result := int_result
  let result ← (( do (undefined_int ()) ) : SailM Int )
  let result : Int :=
    if ((int_result <b 0) : Bool)
    then (int_result -i ((2 ^i 32) *i (round_up (div_real (to_real int_result) (to_real (2 ^i 32))))))
    else (int_result -i ((2 ^i 32) *i (round_down (div_real (to_real int_result) (to_real (2 ^i 32))))))
  let z ← (( do
    if (((int_result <b (Neg.neg (2 ^i 31))) || (int_result >b ((2 ^i 31) -i 1))) : Bool)
    then
      (do
        (FPProcessException FPExc_InvalidOp fpcr)
        (pure 0#1))
    else
    (do
    if ((bne error (div_real (to_real 0) (to_real 1))) : Bool)
    then
      (do
        (FPProcessException FPExc_Inexact fpcr)
        (pure 0#1))
    else
    (if (((sign == 1#1) && (eq_real value_name (div_real (to_real 0) (to_real 1)))) : Bool)
    then (pure 0#1)
    else
    (if ((((sign == 0#1) && (eq_real value_name (div_real (to_real 0) (to_real 1)))) && (! (IsZero (Sail.BitVec.extractLsb op 51 0)))) : Bool)
    then (pure 0#1)
    else (pure z)))) ) : SailM (BitVec 1) )
  let result : Int :=
    if ((BEq.beq fptype FPType_Infinity) : Bool)
    then 0
    else result
  let result := result
  (pure ((integer_subrange result (N -i 1) 0), z))

/-- Type quantifiers: n : Int, width : Nat, List.elem width [8, 16, 32, 64] -/
def X_read (n : Int) (width : Nat) : SailM (BitVec width) := do
  sail_assert ((n ≥b 0) && (n ≤b 31)) "src/v8_base.sail:22319.27-22319.28"
  sail_assert ((width == 8) || ((width == 16) || ((width == 32) || (width == 64)))) "src/v8_base.sail:22320.63-22320.64"
  if ((n != 31) : Bool)
  then (pure (Sail.BitVec.extractLsb (← (get_R n)) (width -i 1) 0))
  else (pure (Zeros (n := width)))

/-- Type quantifiers: n : Int, width : Nat, List.elem width [8, 16, 32, 64, 128] -/
def V_read (n : Int) (width : Nat) : SailM (BitVec width) := do
  sail_assert ((n ≥b 0) && (n ≤b 31)) "src/v8_base.sail:22333.27-22333.28"
  sail_assert ((width == 8) || ((width == 16) || ((width == 32) || ((width == 64) || (width == 128))))) "src/v8_base.sail:22334.78-22334.79"
  (pure (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg _Z) n) (width -i 1) 0))

/-- Type quantifiers: n : Int, part : Int, width : Nat, width ≥ 0 -/
def Vpart_read (n : Int) (part : Int) (width : Nat) : SailM (BitVec width) := do
  sail_assert ((n ≥b 0) && (n ≤b 31)) "src/v8_base.sail:22343.27-22343.28"
  sail_assert ((part == 0) || (part == 1)) "src/v8_base.sail:22344.32-22344.33"
  if ((part == 0) : Bool)
  then
    (do
      sail_assert (width <b 128) "src/v8_base.sail:22346.26-22346.27"
      sail_assert (((((width == 8) || (width == 16)) || (width == 32)) || (width == 64)) || (width == 128)) "src/v8_base.sail:22347.57-22347.58"
      (V_read n width))
  else
    (do
      sail_assert ((width == 32) || (width == 64)) "src/v8_base.sail:22350.40-22350.41"
      let vreg ← (( do (V_read n 128) ) : SailM (BitVec 128) )
      (pure (Sail.BitVec.extractLsb vreg ((width *i 2) -i 1) width)))

/-- Type quantifiers: n : Int, part : Int, width : Nat, width ≥ 0 -/
def Vpart_set (n : Int) (part : Int) (width : Nat) (value_name : (BitVec width)) : SailM Unit := do
  sail_assert ((n ≥b 0) && (n ≤b 31)) "src/v8_base.sail:22361.27-22361.28"
  sail_assert ((part == 0) || (part == 1)) "src/v8_base.sail:22362.32-22362.33"
  if ((part == 0) : Bool)
  then
    (do
      sail_assert (width <b 128) "src/v8_base.sail:22364.26-22364.27"
      sail_assert (((((width == 8) || (width == 16)) || (width == 32)) || (width == 64)) || (width == 128)) "src/v8_base.sail:22365.57-22365.58"
      (V_set n width value_name))
  else
    (do
      sail_assert (width == 64) "src/v8_base.sail:22368.26-22368.27"
      let vreg ← (( do (V_read n 64) ) : SailM (BitVec 64) )
      (V_set n 128 ((Sail.BitVec.extractLsb value_name 63 0) +++ vreg)))

def AArch64_AdvSIMDFPAccessTrap (target_el : (BitVec 2)) : SailM Unit := do
  let preferred_exception_return ← (( do (ThisInstrAddr 64) ) : SailM (BitVec 64) )
  let except ← (( do (undefined_ExceptionRecord ()) ) : SailM ExceptionRecord )
  let vect_offset := (BitVec.toNat 0x0#4)
  let route_to_el2 ← (( do (((pure (target_el == EL1)) <&&> (do (EL2Enabled ()))) <&&> (do (pure ((_get_HCR_EL2_Type_TGE (← readReg HCR_EL2)) == 1#1)))) ) : SailM Bool )
  if (route_to_el2 : Bool)
  then
    (do
      let except ← (( do (ExceptionSyndrome Exception_Uncategorized) ) : SailM ExceptionRecord )
      (AArch64_TakeException EL2 except preferred_exception_return vect_offset))
  else
    (do
      let except ← (( do (ExceptionSyndrome Exception_AdvSIMDFPAccessTrap) ) : SailM ExceptionRecord )
      let except ← do (pure { except with syndrome := ← (do (pure (Sail.BitVec.updateSubrange except.syndrome 24 20 (← (ConditionSyndrome ()))))) })
      (AArch64_TakeException target_el except preferred_exception_return vect_offset))

def SMEAccessTrap (etype : SMEExceptionType) (target_el_in : (BitVec 2)) : SailM Unit := do
  let target_el : (BitVec 2) := target_el_in
  sail_assert ((BitVec.toNat target_el) ≥b (BitVec.toNat (← readReg PSTATE).EL)) "src/v8_base.sail:29351.45-29351.46"
  let target_el : (BitVec 2) :=
    if ((target_el == EL0) : Bool)
    then EL1
    else target_el
  let route_to_el2 ← (( do (((pure (((← readReg PSTATE).EL == EL0) && (target_el == EL1))) <&&> (do (EL2Enabled ()))) <&&> (do (pure ((_get_HCR_EL2_Type_TGE (← readReg HCR_EL2)) == 1#1)))) ) : SailM Bool )
  let except ← (( do (ExceptionSyndrome Exception_SMEAccessTrap) ) : SailM ExceptionRecord )
  let preferred_exception_return ← (( do (ThisInstrAddr 64) ) : SailM (BitVec 64) )
  let vect_offset := (BitVec.toNat 0x0#4)
  let except : ExceptionRecord :=
    match etype with
    | .SMEExceptionType_AccessTrap => { except with syndrome := (Sail.BitVec.updateSubrange except.syndrome 2 0 0b000#3) }
    | .SMEExceptionType_Streaming => { except with syndrome := (Sail.BitVec.updateSubrange except.syndrome 2 0 0b001#3) }
    | .SMEExceptionType_NotStreaming => { except with syndrome := (Sail.BitVec.updateSubrange except.syndrome 2 0 0b010#3) }
    | .SMEExceptionType_InactiveZA => { except with syndrome := (Sail.BitVec.updateSubrange except.syndrome 2 0 0b011#3) }
    | .SMEExceptionType_InaccessibleZT0 => { except with syndrome := (Sail.BitVec.updateSubrange except.syndrome 2 0 0b100#3) }
  if (route_to_el2 : Bool)
  then (AArch64_TakeException EL2 except preferred_exception_return vect_offset)
  else (AArch64_TakeException target_el except preferred_exception_return vect_offset)

def AArch64_CheckFPAdvSIMDTrap (_ : Unit) : SailM Unit := do
  let _ ← (( do
    if ((←(((pure (HaveEL EL3)) <&&> (do
         (pure ((_get_CPTR_EL3_Type_TFP (← readReg CPTR_EL3)) == 1#1)))) <&&> (do
         (EL3SDDUndefPriority ())))) : Bool)
    then sailThrow ((Error_Undefined ()))
    else (pure ()) ) : SailM Unit )
  let _ ← (( do
    if ((←(((pure ((← readReg PSTATE).EL == EL0)) <||> (do
         ((pure ((← readReg PSTATE).EL == EL1)) <||> (do
           (pure ((← readReg PSTATE).EL == EL2)))))) <&&> (do
         (EL2Enabled ())))) : Bool)
    then
      (do
        if ((←((HaveVirtHostExt ()) <&&> (do
             (pure ((_get_HCR_EL2_Type_E2H (← readReg HCR_EL2)) == 1#1))))) : Bool)
        then
          (do
            let disabled ← (( do (undefined_bool ()) ) : SailM Bool )
            let disabled ← (( do
              let b__0 ← do (pure (_get_CPTR_EL2_Type_FPEN (← readReg CPTR_EL2)))
              if (((Sail.BitVec.extractLsb b__0 0 0) == (0#1 : (BitVec 1))) : Bool)
              then (pure true)
              else
              (do
              if ((b__0 == (0b01#2 : (BitVec 2))) : Bool)
              then (do ((pure ((← readReg PSTATE).EL == EL0)) <&&> (do (pure ((_get_HCR_EL2_Type_TGE (← readReg HCR_EL2)) == 1#1)))))
              else (pure false)) ) : SailM Bool )
            let disabled := disabled
            if (disabled : Bool)
            then (AArch64_AdvSIMDFPAccessTrap EL2)
            else (pure ()))
        else
          (do
            if (((_get_CPTR_EL2_Type_TFP (← readReg CPTR_EL2)) == 1#1) : Bool)
            then (AArch64_AdvSIMDFPAccessTrap EL2)
            else (pure ())))
    else (pure ()) ) : SailM Unit )
  if ((HaveEL EL3) : Bool)
  then
    (do
      if (((_get_CPTR_EL3_Type_TFP (← readReg CPTR_EL3)) == 1#1) : Bool)
      then
        (do
          if ((← (EL3SDDUndef ())) : Bool)
          then sailThrow ((Error_Undefined ()))
          else (AArch64_AdvSIMDFPAccessTrap EL3))
      else (pure ()))
  else (pure ())

def AArch64_CheckFPEnabled (_ : Unit) : SailM Unit := do
  let _ ← (( do
    if ((←(((pure ((← readReg PSTATE).EL == EL0)) <||> (do
         (pure ((← readReg PSTATE).EL == EL1)))) <&&> (do
         (pure (! (← (IsInHost ()))))))) : Bool)
    then
      (do
        let disabled ← (( do (undefined_bool ()) ) : SailM Bool )
        let disabled ← (( do
          let b__0 ← do (pure (_get_CPACR_EL1_Type_FPEN (← readReg CPACR_EL1)))
          if (((Sail.BitVec.extractLsb b__0 0 0) == (0#1 : (BitVec 1))) : Bool)
          then (pure true)
          else
          (do
          if ((b__0 == (0b01#2 : (BitVec 2))) : Bool)
          then (do (pure ((← readReg PSTATE).EL == EL0)))
          else (pure false)) ) : SailM Bool )
        let disabled := disabled
        if (disabled : Bool)
        then (AArch64_AdvSIMDFPAccessTrap EL1)
        else (pure ()))
    else (pure ()) ) : SailM Unit )
  (AArch64_CheckFPAdvSIMDTrap ())

def AArch64_CheckFPAdvSIMDEnabled (_ : Unit) : SailM Unit := do
  (AArch64_CheckFPEnabled ())
  if ((←(((HaveSME ()) <&&> (do
       (pure ((← readReg PSTATE).SM == 1#1)))) <&&> (do
       (pure (! (← (IsFullA64Enabled ()))))))) : Bool)
  then (SMEAccessTrap SMEExceptionType_Streaming (← readReg PSTATE).EL)
  else (pure ())

def CheckFPEnabled64 (_ : Unit) : SailM Unit := do
  (AArch64_CheckFPEnabled ())

def CheckFPAdvSIMDEnabled64 (_ : Unit) : SailM Unit := do
  (AArch64_CheckFPAdvSIMDEnabled ())

/-- Type quantifiers: d : Nat, datasize : Nat, elements : Int, esize : Nat, m : Nat, n : Nat, k_sub_op : Bool, 0 ≤ n ∧ n ≤ 31 ∧ 0 ≤ m ∧ m ≤ 31 ∧ List.elem esize [8, 16, 32, 64] ∧ List.elem datasize [8, 16, 32, 64, 128] ∧ 0 ≤ d ∧ d ≤ 31 -/
def execute_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd (d : Nat) (datasize : Nat) (elements : Int) (esize : Nat) (m : Nat) (n : Nat) (sub_op : Bool) : SailM Unit := do
  (CheckFPAdvSIMDEnabled64 ())
  let operand1 ← (( do (V_read n datasize) ) : SailM (BitVec datasize) )
  let operand2 ← (( do (V_read m datasize) ) : SailM (BitVec datasize) )
  let result ← (( do (undefined_bitvector datasize) ) : SailM (BitVec datasize) )
  let element1 ← (( do (undefined_bitvector esize) ) : SailM (BitVec esize) )
  let element2 ← (( do (undefined_bitvector esize) ) : SailM (BitVec esize) )
  let (element1, element2, result) ← (( do
    let loop_e_lower := 0
    let loop_e_upper := (elements -i 1)
    let mut loop_vars := (element1, element2, result)
    for e in [loop_e_lower:loop_e_upper:1]i do
      let (element1, element2, result) := loop_vars
      loop_vars ← do
        let element1 ← do (Elem_read operand1 e esize)
        let element2 ← do (Elem_read operand2 e esize)
        let result ← (( do
          if (sub_op : Bool)
          then (do (Elem_set result e esize (element1 - element2)))
          else (do (Elem_set result e esize (element1 + element2))) ) : SailM (BitVec datasize) )
        (pure (element1, element2, result))
    (pure loop_vars) ) : SailM ((BitVec esize) × (BitVec esize) × (BitVec datasize)) )
  (V_set d datasize result)

/-- Type quantifiers: d : Nat, datasize : Nat, k_invert : Bool, m : Nat, n : Nat, 0 ≤ n ∧ n ≤ 31 ∧ 0 ≤ m ∧ m ≤ 31 ∧ List.elem datasize [64, 128] ∧ 0 ≤ d ∧ d ≤ 31 -/
def execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr (d : Nat) (datasize : Nat) (invert : Bool) (m : Nat) (n : Nat) (op : LogicalOp) : SailM Unit := do
  (CheckFPAdvSIMDEnabled64 ())
  let operand1 ← (( do (V_read n datasize) ) : SailM (BitVec datasize) )
  let operand2 ← (( do (V_read m datasize) ) : SailM (BitVec datasize) )
  let result ← (( do (undefined_bitvector datasize) ) : SailM (BitVec datasize) )
  let operand2 : (BitVec datasize) :=
    if (invert : Bool)
    then (Complement.complement operand2)
    else operand2
  let result : (BitVec datasize) :=
    match op with
    | .LogicalOp_AND => (operand1 &&& operand2)
    | .LogicalOp_ORR => (operand1 ||| operand2)
    | _ => result
  (V_set d datasize result)

/-- Type quantifiers: a : Nat, d : Nat, m : Nat, n : Nat, 0 ≤ n ∧ n ≤ 31 ∧ 0 ≤ m ∧ m ≤ 31 ∧ 0 ≤ d ∧ d ≤ 31 ∧ 0 ≤ a ∧ a ≤ 31 -/
def execute_aarch64_instrs_vector_crypto_sha3_bcax (a : Nat) (d : Nat) (m : Nat) (n : Nat) : SailM Unit := do
  (AArch64_CheckFPAdvSIMDEnabled ())
  let Vm ← (( do (V_read m 128) ) : SailM (BitVec 128) )
  let Vn ← (( do (V_read n 128) ) : SailM (BitVec 128) )
  let Va ← (( do (V_read a 128) ) : SailM (BitVec 128) )
  (V_set d 128 (Vn ^^^ (Vm &&& (Complement.complement Va))))

/-- Type quantifiers: d : Nat, datasize : Nat, m : Nat, n : Nat, 0 ≤ n ∧ n ≤ 31 ∧ 0 ≤ m ∧ m ≤ 31 ∧ List.elem datasize [64, 128] ∧ 0 ≤ d ∧ d ≤ 31 -/
def execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor (d : Nat) (datasize : Nat) (m : Nat) (n : Nat) (op : VBitOp) : SailM Unit := do
  (CheckFPAdvSIMDEnabled64 ())
  let operand1 ← (( do (undefined_bitvector datasize) ) : SailM (BitVec datasize) )
  let operand2 ← (( do (undefined_bitvector datasize) ) : SailM (BitVec datasize) )
  let operand3 ← (( do (undefined_bitvector datasize) ) : SailM (BitVec datasize) )
  let operand4 ← (( do (V_read n datasize) ) : SailM (BitVec datasize) )
  let (operand1, operand2, operand3) ← (( do
    match op with
    | .VBitOp_VEOR =>
      (do
        let operand1 ← do (V_read m datasize)
        let operand2 : (BitVec datasize) := (Zeros (n := datasize))
        let operand3 : (BitVec datasize) := (Ones (n := datasize))
        (pure (operand1, operand2, operand3)))
    | .VBitOp_VBSL =>
      (do
        let operand1 ← do (V_read m datasize)
        let operand2 : (BitVec datasize) := operand1
        let operand3 ← do (V_read d datasize)
        (pure (operand1, operand2, operand3)))
    | .VBitOp_VBIT =>
      (do
        let operand1 ← do (V_read d datasize)
        let operand2 : (BitVec datasize) := operand1
        let operand3 ← do (V_read m datasize)
        (pure (operand1, operand2, operand3)))
    | .VBitOp_VBIF =>
      (do
        let operand1 ← do (V_read d datasize)
        let operand2 : (BitVec datasize) := operand1
        let operand3 ← do (pure (Complement.complement (← (V_read m datasize))))
        (pure (operand1, operand2, operand3))) ) : SailM ((BitVec datasize) × (BitVec datasize) × (BitVec datasize)) )
  let operand3 := operand3
  let operand2 := operand2
  let operand1 := operand1
  (V_set d datasize (operand1 ^^^ ((operand2 ^^^ operand4) &&& operand3)))

/-- Type quantifiers: d : Nat, datasize : Nat, elements : Int, esize : Nat, n : Nat, 0 ≤ n ∧ n ≤ 31 ∧ List.elem esize [8, 16, 32, 64, 128, 256] ∧ List.elem datasize [64, 128] ∧ 0 ≤ d ∧ d ≤ 31 -/
def execute_aarch64_instrs_vector_transfer_integer_dup (d : Nat) (datasize : Nat) (elements : Int) (esize : Nat) (n : Nat) : SailM Unit := do
  (CheckFPAdvSIMDEnabled64 ())
  sail_assert ((((esize == 8) || (esize == 16)) || (esize == 32)) || (esize == 64)) "src/instrs64.sail:10541.48-10541.49"
  let element ← (( do (X_read n esize) ) : SailM (BitVec esize) )
  let result ← (( do (undefined_bitvector datasize) ) : SailM (BitVec datasize) )
  let result ← (( do
    let loop_e_lower := 0
    let loop_e_upper := (elements -i 1)
    let mut loop_vars := result
    for e in [loop_e_lower:loop_e_upper:1]i do
      let result := loop_vars
      loop_vars ← do (Elem_set result e esize element)
    (pure loop_vars) ) : SailM (BitVec datasize) )
  (V_set d datasize result)

/-- Type quantifiers: a : Nat, d : Nat, m : Nat, n : Nat, 0 ≤ n ∧ n ≤ 31 ∧ 0 ≤ m ∧ m ≤ 31 ∧ 0 ≤ d ∧ d ≤ 31 ∧ 0 ≤ a ∧ a ≤ 31 -/
def execute_aarch64_instrs_vector_crypto_sha3_eor3 (a : Nat) (d : Nat) (m : Nat) (n : Nat) : SailM Unit := do
  (AArch64_CheckFPAdvSIMDEnabled ())
  let Vm ← (( do (V_read m 128) ) : SailM (BitVec 128) )
  let Vn ← (( do (V_read n 128) ) : SailM (BitVec 128) )
  let Va ← (( do (V_read a 128) ) : SailM (BitVec 128) )
  (V_set d 128 ((Vn ^^^ Vm) ^^^ Va))

/-- Type quantifiers: d : Nat, datasize : Nat, m : Nat, n : Nat, position : Int, 0 ≤ n ∧ n ≤ 31 ∧ 0 ≤ m ∧ m ≤ 31 ∧ List.elem datasize [64, 128] ∧ 0 ≤ d ∧ d ≤ 31 -/
def execute_aarch64_instrs_vector_transfer_vector_extract (d : Nat) (datasize : Nat) (m : Nat) (n : Nat) (position : Int) : SailM Unit := do
  (CheckFPAdvSIMDEnabled64 ())
  let hi ← (( do (V_read m datasize) ) : SailM (BitVec datasize) )
  let lo ← (( do (V_read n datasize) ) : SailM (BitVec datasize) )
  let concat : (BitVec (datasize * 2)) := (hi +++ lo)
  sail_assert ((0 ≤b position) && (((position +i datasize) -i 1) <b (datasize *i 2))) "src/instrs64.sail:10696.83-10696.84"
  (V_set d datasize (Sail.BitVec.extractLsb concat ((position +i datasize) -i 1) position))

/-- Type quantifiers: d : Nat, fltsize : Nat, intsize : Nat, k_is_unsigned : Bool, n : Nat, part : Nat, List.elem part [0, 1] ∧ 0 ≤ n ∧ n ≤ 31 ∧ List.elem intsize [32, 64] ∧ List.elem fltsize [16, 32, 64, 128] ∧ 0 ≤ d ∧ d ≤ 31 -/
def execute_aarch64_instrs_float_convert_int (d : Nat) (fltsize : Nat) (intsize : Nat) (n : Nat) (op : FPConvOp) (part : Nat) (rounding : FPRounding) (is_unsigned : Bool) : SailM Unit := do
  let _ ← (( do
    if ((BEq.beq op FPConvOp_CVT_FtoI_JS) : Bool)
    then (CheckFPAdvSIMDEnabled64 ())
    else (CheckFPEnabled64 ()) ) : SailM Unit )
  let fpcr ← (( do (FPCR_read ()) ) : SailM FPCRType )
  let merge ← (( do (IsMerging fpcr) ) : SailM Bool )
  let fsize :=
    if (((BEq.beq op FPConvOp_CVT_ItoF) && merge) : Bool)
    then 128
    else fltsize
  let fltval ← (( do (undefined_bitvector fsize) ) : SailM (BitVec fsize) )
  let intval ← (( do (undefined_bitvector intsize) ) : SailM (BitVec intsize) )
  match op with
  | .FPConvOp_CVT_FtoI =>
    (do
      let fltval ← (( do (V_read n fsize) ) : SailM (BitVec fsize) )
      sail_assert ((((fsize == 16) || (fsize == 32)) || (fsize == 64)) && (((intsize == 16) || (intsize == 32)) || (intsize == 64))) "src/instrs64.sail:14270.80-14270.81"
      let intval ← (( do (FPToFixed fltval 0 is_unsigned fpcr rounding intsize) ) : SailM (BitVec intsize) )
      (X_set d intsize intval))
  | .FPConvOp_CVT_ItoF =>
    (do
      let intval ← (( do (X_read n intsize) ) : SailM (BitVec intsize) )
      let fltval ← (( do
        if (merge : Bool)
        then (V_read d fsize)
        else (pure (Zeros (n := fsize))) ) : SailM (BitVec fsize) )
      sail_assert ((((fltsize == 16) || (fltsize == 32)) || (fltsize == 64)) && (((intsize == 16) || (intsize == 32)) || (intsize == 64))) "src/instrs64.sail:14278.82-14278.83"
      let fltval ← do (Elem_set fltval 0 fltsize (← (FixedToFP intval 0 is_unsigned fpcr rounding fltsize)))
      (V_set d fsize fltval))
  | .FPConvOp_MOV_FtoI =>
    (do
      let fltval ← (( do (Vpart_read n part fsize) ) : SailM (BitVec fsize) )
      sail_assert ((fsize ≥b 0) && (intsize ≥b fsize)) "src/instrs64.sail:14284.63-14284.64"
      let intval : (BitVec intsize) := (Sail.BitVec.zeroExtend fltval intsize)
      (X_set d intsize intval))
  | .FPConvOp_MOV_ItoF =>
    (do
      let intval ← (( do (X_read n intsize) ) : SailM (BitVec intsize) )
      sail_assert ((0 ≤b (fsize -i 1)) && ((fsize -i 1) <b intsize)) "src/instrs64.sail:14290.70-14290.71"
      let fltval : (BitVec fsize) := (Sail.BitVec.extractLsb intval (fsize -i 1) 0)
      (Vpart_set d part fsize fltval))
  | .FPConvOp_CVT_FtoI_JS =>
    (do
      let z ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
      let fltval ← (( do (V_read n fsize) ) : SailM (BitVec fsize) )
      sail_assert (fsize == 64) "src/instrs64.sail:14297.41-14297.42"
      sail_assert (intsize == 32) "src/instrs64.sail:14298.43-14298.44"
      let (intval, z) ← (( do
        let (tup__0, tup__1) ← do (FPToFixedJS fltval fpcr true intsize)
        let intval : (BitVec intsize) := tup__0
        let z : (BitVec 1) := tup__1
        (pure (intval, z)) ) : SailM ((BitVec intsize) × (BitVec 1)) )
      let split_vec := ((0#1 +++ z) +++ 0b00#2)
      writeReg PSTATE { (← readReg PSTATE) with N := (Sail.BitVec.extractLsb split_vec 3 3) }
      writeReg PSTATE { (← readReg PSTATE) with Z := (Sail.BitVec.extractLsb split_vec 2 2) }
      writeReg PSTATE { (← readReg PSTATE) with C := (Sail.BitVec.extractLsb split_vec 1 1) }
      writeReg PSTATE { (← readReg PSTATE) with V := (Sail.BitVec.extractLsb split_vec 0 0) }
      (X_set d intsize intval))

/-- Type quantifiers: d : Nat, dst_index : Int, esize : Nat, idxdsize : Nat, n : Nat, src_index : Int, 0 ≤ n ∧ n ≤ 31 ∧ List.elem idxdsize [64, 128] ∧ List.elem esize [8, 16, 32, 64, 128, 256] ∧ 0 ≤ d ∧ d ≤ 31 -/
def execute_aarch64_instrs_vector_transfer_vector_insert (d : Nat) (dst_index : Int) (esize : Nat) (idxdsize : Nat) (n : Nat) (src_index : Int) : SailM Unit := do
  (CheckFPAdvSIMDEnabled64 ())
  let operand ← (( do (V_read n idxdsize) ) : SailM (BitVec idxdsize) )
  let result ← (( do (V_read d 128) ) : SailM (BitVec 128) )
  let result ← do (Elem_set result dst_index esize (← (Elem_read operand src_index esize)))
  (V_set d 128 result)

/-- Type quantifiers: d : Nat, datasize : Nat, esize : Nat, index : Int, n : Nat, 0 ≤ n ∧ n ≤ 31 ∧ List.elem esize [8, 16, 32, 64, 128, 256] ∧ datasize = 128 ∧ 0 ≤ d ∧ d ≤ 31 -/
def execute_aarch64_instrs_vector_transfer_integer_insert (d : Nat) (datasize : Nat) (esize : Nat) (index : Int) (n : Nat) : SailM Unit := do
  (CheckFPAdvSIMDEnabled64 ())
  sail_assert ((((esize == 8) || (esize == 16)) || (esize == 32)) || (esize == 64)) "src/instrs64.sail:22661.48-22661.49"
  let element ← (( do (X_read n esize) ) : SailM (BitVec esize) )
  let result ← (( do (V_read d datasize) ) : SailM (BitVec datasize) )
  let result ← do (Elem_set result index esize element)
  (V_set d datasize result)

/-- Type quantifiers: d : Nat, m : Nat, n : Nat, 0 ≤ n ∧ n ≤ 31 ∧ 0 ≤ m ∧ m ≤ 31 ∧ 0 ≤ d ∧ d ≤ 31 -/
def execute_aarch64_instrs_vector_crypto_sha3_rax1 (d : Nat) (m : Nat) (n : Nat) : SailM Unit := do
  (AArch64_CheckFPAdvSIMDEnabled ())
  let Vm ← (( do (V_read m 128) ) : SailM (BitVec 128) )
  let Vn ← (( do (V_read n 128) ) : SailM (BitVec 128) )
  (V_set d 128 (Vn ^^^ ((← (ROL (Sail.BitVec.extractLsb Vm 127 64) 1)) +++ (← (ROL (Sail.BitVec.extractLsb Vm 63 0) 1)))))

/-- Type quantifiers: containers : Int, d : Nat, datasize : Nat, elements_per_container : Int, esize : Nat, n : Nat, 0 ≤ n ∧ n ≤ 31 ∧ List.elem esize [8, 16, 32, 64] ∧ List.elem datasize [64, 128] ∧ 0 ≤ d ∧ d ≤ 31 -/
def execute_aarch64_instrs_vector_arithmetic_unary_rev (containers : Int) (d : Nat) (datasize : Nat) (elements_per_container : Int) (esize : Nat) (n : Nat) : SailM Unit := do
  (CheckFPAdvSIMDEnabled64 ())
  let operand ← (( do (V_read n datasize) ) : SailM (BitVec datasize) )
  let result ← (( do (undefined_bitvector datasize) ) : SailM (BitVec datasize) )
  let element : Int := 0
  let rev_element ← (( do (undefined_int ()) ) : SailM Int )
  let (element, result, rev_element) ← (( do
    let loop_c_lower := 0
    let loop_c_upper := (containers -i 1)
    let mut loop_vars := (element, result, rev_element)
    for c in [loop_c_lower:loop_c_upper:1]i do
      let (element, result, rev_element) := loop_vars
      loop_vars ← do
        let rev_element : Int := ((element +i elements_per_container) -i 1)
        let (element, result, rev_element) ← (( do
          let loop_e_lower := 0
          let loop_e_upper := (elements_per_container -i 1)
          let mut loop_vars_1 := (element, result, rev_element)
          for e in [loop_e_lower:loop_e_upper:1]i do
            let (element, result, rev_element) := loop_vars_1
            loop_vars_1 ← do
              let result ← (( do
                let rev_element := rev_element
                let element := element
                (Elem_set result rev_element esize (← (Elem_read operand element esize))) ) : SailM (BitVec datasize) )
              let element : Int := (element +i 1)
              let rev_element : Int := (rev_element -i 1)
              (pure (element, result, rev_element))
          (pure loop_vars_1) ) : SailM (Int × (BitVec datasize) × Int) )
        (pure (element, result, rev_element))
    (pure loop_vars) ) : SailM (Int × (BitVec datasize) × Int) )
  (V_set d datasize result)

/-- Type quantifiers: d : Nat, m : Nat, n : Nat, k_part1 : Bool, 0 ≤ n ∧ n ≤ 31 ∧ 0 ≤ m ∧ m ≤ 31 ∧ 0 ≤ d ∧ d ≤ 31 -/
def execute_aarch64_instrs_vector_crypto_sha3op_sha256_hash (d : Nat) (m : Nat) (n : Nat) (part1 : Bool) : SailM Unit := do
  (AArch64_CheckFPAdvSIMDEnabled ())
  let result ← (( do (undefined_bitvector 128) ) : SailM (BitVec 128) )
  let result ← (( do
    if (part1 : Bool)
    then (do (SHA256hash (← (V_read d 128)) (← (V_read n 128)) (← (V_read m 128)) true))
    else (do (SHA256hash (← (V_read n 128)) (← (V_read d 128)) (← (V_read m 128)) false)) ) : SailM (BitVec 128) )
  (V_set d 128 result)

/-- Type quantifiers: d : Nat, n : Nat, 0 ≤ n ∧ n ≤ 31 ∧ 0 ≤ d ∧ d ≤ 31 -/
def execute_aarch64_instrs_vector_crypto_sha2op_sha256_sched0 (d : Nat) (n : Nat) : SailM Unit := do
  (AArch64_CheckFPAdvSIMDEnabled ())
  let operand1 ← (( do (V_read d 128) ) : SailM (BitVec 128) )
  let operand2 ← (( do (V_read n 128) ) : SailM (BitVec 128) )
  let result ← (( do (undefined_bitvector 128) ) : SailM (BitVec 128) )
  let T : (BitVec 128) := ((Sail.BitVec.extractLsb operand2 31 0) +++ (Sail.BitVec.extractLsb operand1 127 32))
  let elt ← (( do (undefined_bitvector 32) ) : SailM (BitVec 32) )
  let (elt, result) ← (( do
    let loop_e_lower := 0
    let loop_e_upper := 3
    let mut loop_vars := (elt, result)
    for e in [loop_e_lower:loop_e_upper:1]i do
      let (elt, result) := loop_vars
      loop_vars ← do
        let elt ← do (Elem_read T e 32)
        let elt : (BitVec 32) := (((ROR elt 7) ^^^ (ROR elt 18)) ^^^ (elt >>> 3))
        let result ← do (Elem_set result e 32 (elt + (← (Elem_read operand1 e 32))))
        (pure (elt, result))
    (pure loop_vars) ) : SailM ((BitVec 32) × (BitVec 128)) )
  (V_set d 128 result)

/-- Type quantifiers: d : Nat, m : Nat, n : Nat, 0 ≤ n ∧ n ≤ 31 ∧ 0 ≤ m ∧ m ≤ 31 ∧ 0 ≤ d ∧ d ≤ 31 -/
def execute_aarch64_instrs_vector_crypto_sha3op_sha256_sched1 (d : Nat) (m : Nat) (n : Nat) : SailM Unit := do
  (AArch64_CheckFPAdvSIMDEnabled ())
  let operand1 ← (( do (V_read d 128) ) : SailM (BitVec 128) )
  let operand2 ← (( do (V_read n 128) ) : SailM (BitVec 128) )
  let operand3 ← (( do (V_read m 128) ) : SailM (BitVec 128) )
  let result ← (( do (undefined_bitvector 128) ) : SailM (BitVec 128) )
  let T0 : (BitVec 128) := ((Sail.BitVec.extractLsb operand3 31 0) +++ (Sail.BitVec.extractLsb operand2 127 32))
  let elt ← (( do (undefined_bitvector 32) ) : SailM (BitVec 32) )
  let T1 : (BitVec 64) := (Sail.BitVec.extractLsb operand3 127 64)
  let (elt, result) ← (( do
    let loop_e_lower := 0
    let loop_e_upper := 1
    let mut loop_vars := (elt, result)
    for e in [loop_e_lower:loop_e_upper:1]i do
      let (elt, result) := loop_vars
      loop_vars ← do
        let elt ← do (Elem_read T1 e 32)
        let elt : (BitVec 32) := (((ROR elt 17) ^^^ (ROR elt 19)) ^^^ (elt >>> 10))
        let elt ← do (pure ((elt + (← (Elem_read operand1 e 32))) + (← (Elem_read T0 e 32))))
        let result ← do (Elem_set result e 32 elt)
        (pure (elt, result))
    (pure loop_vars) ) : SailM ((BitVec 32) × (BitVec 128)) )
  let T1 : (BitVec 64) := (Sail.BitVec.extractLsb result 63 0)
  let (elt, result) ← (( do
    let loop_e_lower := 2
    let loop_e_upper := 3
    let mut loop_vars_1 := (elt, result)
    for e in [loop_e_lower:loop_e_upper:1]i do
      let (elt, result) := loop_vars_1
      loop_vars_1 ← do
        let elt ← do (Elem_read T1 (e -i 2) 32)
        let elt : (BitVec 32) := (((ROR elt 17) ^^^ (ROR elt 19)) ^^^ (elt >>> 10))
        let elt ← do (pure ((elt + (← (Elem_read operand1 e 32))) + (← (Elem_read T0 e 32))))
        let result ← do (Elem_set result e 32 elt)
        (pure (elt, result))
    (pure loop_vars_1) ) : SailM ((BitVec 32) × (BitVec 128)) )
  (V_set d 128 result)

/-- Type quantifiers: d : Nat, m : Nat, n : Nat, 0 ≤ n ∧ n ≤ 31 ∧ 0 ≤ m ∧ m ≤ 31 ∧ 0 ≤ d ∧ d ≤ 31 -/
def execute_aarch64_instrs_vector_crypto_sha512_sha512h (d : Nat) (m : Nat) (n : Nat) : SailM Unit := do
  (AArch64_CheckFPAdvSIMDEnabled ())
  let Vtmp ← (( do (undefined_bitvector 128) ) : SailM (BitVec 128) )
  let x ← (( do (V_read n 128) ) : SailM (BitVec 128) )
  let y ← (( do (V_read m 128) ) : SailM (BitVec 128) )
  let w ← (( do (V_read d 128) ) : SailM (BitVec 128) )
  let MSigma1 : (BitVec 64) := (((ROR (Sail.BitVec.extractLsb y 127 64) 14) ^^^ (ROR (Sail.BitVec.extractLsb y 127 64) 18)) ^^^ (ROR (Sail.BitVec.extractLsb y 127 64) 41))
  let Vtmp : (BitVec 128) := (Sail.BitVec.updateSubrange Vtmp 127 64 (((Sail.BitVec.extractLsb y 127 64) &&& (Sail.BitVec.extractLsb x 63 0)) ^^^ ((Complement.complement (Sail.BitVec.extractLsb y 127 64)) &&& (Sail.BitVec.extractLsb x 127 64))))
  let Vtmp : (BitVec 128) := (Sail.BitVec.updateSubrange Vtmp 127 64 (((Sail.BitVec.extractLsb Vtmp 127 64) + MSigma1) + (Sail.BitVec.extractLsb w 127 64)))
  let tmp : (BitVec 64) := ((Sail.BitVec.extractLsb Vtmp 127 64) + (Sail.BitVec.extractLsb y 63 0))
  let MSigma1 : (BitVec 64) := (((ROR tmp 14) ^^^ (ROR tmp 18)) ^^^ (ROR tmp 41))
  let Vtmp : (BitVec 128) := (Sail.BitVec.updateSubrange Vtmp 63 0 ((tmp &&& (Sail.BitVec.extractLsb y 127 64)) ^^^ ((Complement.complement tmp) &&& (Sail.BitVec.extractLsb x 63 0))))
  let Vtmp : (BitVec 128) := (Sail.BitVec.updateSubrange Vtmp 63 0 (((Sail.BitVec.extractLsb Vtmp 63 0) + MSigma1) + (Sail.BitVec.extractLsb w 63 0)))
  (V_set d 128 Vtmp)

/-- Type quantifiers: d : Nat, m : Nat, n : Nat, 0 ≤ n ∧ n ≤ 31 ∧ 0 ≤ m ∧ m ≤ 31 ∧ 0 ≤ d ∧ d ≤ 31 -/
def execute_aarch64_instrs_vector_crypto_sha512_sha512h2 (d : Nat) (m : Nat) (n : Nat) : SailM Unit := do
  (AArch64_CheckFPAdvSIMDEnabled ())
  let Vtmp ← (( do (undefined_bitvector 128) ) : SailM (BitVec 128) )
  let x ← (( do (V_read n 128) ) : SailM (BitVec 128) )
  let y ← (( do (V_read m 128) ) : SailM (BitVec 128) )
  let w ← (( do (V_read d 128) ) : SailM (BitVec 128) )
  let NSigma0 : (BitVec 64) := (((ROR (Sail.BitVec.extractLsb y 63 0) 28) ^^^ (ROR (Sail.BitVec.extractLsb y 63 0) 34)) ^^^ (ROR (Sail.BitVec.extractLsb y 63 0) 39))
  let Vtmp : (BitVec 128) := (Sail.BitVec.updateSubrange Vtmp 127 64 ((((Sail.BitVec.extractLsb x 63 0) &&& (Sail.BitVec.extractLsb y 127 64)) ^^^ ((Sail.BitVec.extractLsb x 63 0) &&& (Sail.BitVec.extractLsb y 63 0))) ^^^ ((Sail.BitVec.extractLsb y 127 64) &&& (Sail.BitVec.extractLsb y 63 0))))
  let Vtmp : (BitVec 128) := (Sail.BitVec.updateSubrange Vtmp 127 64 (((Sail.BitVec.extractLsb Vtmp 127 64) + NSigma0) + (Sail.BitVec.extractLsb w 127 64)))
  let NSigma0 : (BitVec 64) := (((ROR (Sail.BitVec.extractLsb Vtmp 127 64) 28) ^^^ (ROR (Sail.BitVec.extractLsb Vtmp 127 64) 34)) ^^^ (ROR (Sail.BitVec.extractLsb Vtmp 127 64) 39))
  let Vtmp : (BitVec 128) := (Sail.BitVec.updateSubrange Vtmp 63 0 ((((Sail.BitVec.extractLsb Vtmp 127 64) &&& (Sail.BitVec.extractLsb y 63 0)) ^^^ ((Sail.BitVec.extractLsb Vtmp 127 64) &&& (Sail.BitVec.extractLsb y 127 64))) ^^^ ((Sail.BitVec.extractLsb y 127 64) &&& (Sail.BitVec.extractLsb y 63 0))))
  let Vtmp : (BitVec 128) := (Sail.BitVec.updateSubrange Vtmp 63 0 (((Sail.BitVec.extractLsb Vtmp 63 0) + NSigma0) + (Sail.BitVec.extractLsb w 63 0)))
  (V_set d 128 Vtmp)

/-- Type quantifiers: d : Nat, n : Nat, 0 ≤ n ∧ n ≤ 31 ∧ 0 ≤ d ∧ d ≤ 31 -/
def execute_aarch64_instrs_vector_crypto_sha512_sha512su0 (d : Nat) (n : Nat) : SailM Unit := do
  (AArch64_CheckFPAdvSIMDEnabled ())
  let Vtmp ← (( do (undefined_bitvector 128) ) : SailM (BitVec 128) )
  let x ← (( do (V_read n 128) ) : SailM (BitVec 128) )
  let w ← (( do (V_read d 128) ) : SailM (BitVec 128) )
  let sig0 : (BitVec 64) := (((ROR (Sail.BitVec.extractLsb w 127 64) 1) ^^^ (ROR (Sail.BitVec.extractLsb w 127 64) 8)) ^^^ (0b0000000#7 +++ (Sail.BitVec.extractLsb w 127 71)))
  let Vtmp : (BitVec 128) := (Sail.BitVec.updateSubrange Vtmp 63 0 ((Sail.BitVec.extractLsb w 63 0) + sig0))
  let sig0 : (BitVec 64) := (((ROR (Sail.BitVec.extractLsb x 63 0) 1) ^^^ (ROR (Sail.BitVec.extractLsb x 63 0) 8)) ^^^ (0b0000000#7 +++ (Sail.BitVec.extractLsb x 63 7)))
  let Vtmp : (BitVec 128) := (Sail.BitVec.updateSubrange Vtmp 127 64 ((Sail.BitVec.extractLsb w 127 64) + sig0))
  (V_set d 128 Vtmp)

/-- Type quantifiers: d : Nat, m : Nat, n : Nat, 0 ≤ n ∧ n ≤ 31 ∧ 0 ≤ m ∧ m ≤ 31 ∧ 0 ≤ d ∧ d ≤ 31 -/
def execute_aarch64_instrs_vector_crypto_sha512_sha512su1 (d : Nat) (m : Nat) (n : Nat) : SailM Unit := do
  (AArch64_CheckFPAdvSIMDEnabled ())
  let Vtmp ← (( do (undefined_bitvector 128) ) : SailM (BitVec 128) )
  let x ← (( do (V_read n 128) ) : SailM (BitVec 128) )
  let y ← (( do (V_read m 128) ) : SailM (BitVec 128) )
  let w ← (( do (V_read d 128) ) : SailM (BitVec 128) )
  let sig1 : (BitVec 64) := (((ROR (Sail.BitVec.extractLsb x 127 64) 19) ^^^ (ROR (Sail.BitVec.extractLsb x 127 64) 61)) ^^^ (0b000000#6 +++ (Sail.BitVec.extractLsb x 127 70)))
  let Vtmp : (BitVec 128) := (Sail.BitVec.updateSubrange Vtmp 127 64 (((Sail.BitVec.extractLsb w 127 64) + sig1) + (Sail.BitVec.extractLsb y 127 64)))
  let sig1 : (BitVec 64) := (((ROR (Sail.BitVec.extractLsb x 63 0) 19) ^^^ (ROR (Sail.BitVec.extractLsb x 63 0) 61)) ^^^ (0b000000#6 +++ (Sail.BitVec.extractLsb x 63 6)))
  let Vtmp : (BitVec 128) := (Sail.BitVec.updateSubrange Vtmp 63 0 (((Sail.BitVec.extractLsb w 63 0) + sig1) + (Sail.BitVec.extractLsb y 63 0)))
  (V_set d 128 Vtmp)

/-- Type quantifiers: d : Nat, datasize : Int, elements : Int, esize : Int, n : Nat, shift : Int, 0 ≤ n ∧ n ≤ 31 ∧ 0 ≤ d ∧ d ≤ 31 -/
def execute_aarch64_instrs_vector_shift_left_sisd (d : Nat) (datasize : Int) (elements : Int) (esize : Int) (n : Nat) (shift : Int) : SailM Unit := do
  (CheckFPAdvSIMDEnabled64 ())
  sail_assert (((((datasize == 8) || (datasize == 16)) || (datasize == 32)) || (datasize == 64)) || (datasize == 128)) "src/instrs64.sail:44321.56-44321.57"
  let operand ← (( do (V_read n datasize) ) : SailM (BitVec datasize) )
  let result ← (( do (undefined_bitvector datasize) ) : SailM (BitVec datasize) )
  let result ← (( do
    let loop_e_lower := 0
    let loop_e_upper := (elements -i 1)
    let mut loop_vars := result
    for e in [loop_e_lower:loop_e_upper:1]i do
      let result := loop_vars
      loop_vars ← do
        sail_assert (esize ≥b 0) "src/instrs64.sail:44325.38-44325.39"
        sail_assert (((e *i esize) ≤b (((e *i esize) +i esize) -i 1)) || ((! ((e ≥b 0) && (((e +i 1) *i esize) ≤b datasize))) || (! (((((datasize == 8) || (datasize == 16)) || (datasize == 32)) || (datasize == 64)) || (datasize == 128))))) "src/instrs64.sail:44326.179-44326.180"
        (Elem_set result e esize ((← (Elem_read operand e esize)) <<< shift))
    (pure loop_vars) ) : SailM (BitVec datasize) )
  (V_set d datasize result)

/-- Type quantifiers: d : Nat, datasize : Int, elements : Int, esize : Int, n : Nat, shift : Int, 0 ≤ n ∧ n ≤ 31 ∧ 0 ≤ d ∧ d ≤ 31 -/
def execute_aarch64_instrs_vector_shift_right_insert_sisd (d : Nat) (datasize : Int) (elements : Int) (esize : Int) (n : Nat) (shift : Int) : SailM Unit := do
  (CheckFPAdvSIMDEnabled64 ())
  sail_assert (((((datasize == 8) || (datasize == 16)) || (datasize == 32)) || (datasize == 64)) || (datasize == 128)) "src/instrs64.sail:49719.56-49719.57"
  let operand ← (( do (V_read n datasize) ) : SailM (BitVec datasize) )
  let operand2 ← (( do (V_read d datasize) ) : SailM (BitVec datasize) )
  let result ← (( do (undefined_bitvector datasize) ) : SailM (BitVec datasize) )
  sail_assert (esize ≥b 0) "src/instrs64.sail:49723.34-49723.35"
  let mask : (BitVec esize) := ((Ones (n := esize)) >>> shift)
  let shifted ← (( do (undefined_bitvector esize) ) : SailM (BitVec esize) )
  let (result, shifted) ← (( do
    let loop_e_lower := 0
    let loop_e_upper := (elements -i 1)
    let mut loop_vars := (result, shifted)
    for e in [loop_e_lower:loop_e_upper:1]i do
      let (result, shifted) := loop_vars
      loop_vars ← do
        sail_assert (((e *i esize) ≤b (((e *i esize) +i esize) -i 1)) || ((! ((e ≥b 0) && (((e +i 1) *i esize) ≤b datasize))) || ((! (esize ≥b 0)) || (! (((((datasize == 8) || (datasize == 16)) || (datasize == 32)) || (datasize == 64)) || (datasize == 128)))))) "src/instrs64.sail:49727.198-49727.199"
        let shifted ← do (pure ((← (Elem_read operand e esize)) >>> shift))
        let result ← do (Elem_set result e esize (((← (Elem_read operand2 e esize)) &&& (Complement.complement mask)) ||| shifted))
        (pure (result, shifted))
    (pure loop_vars) ) : SailM ((BitVec datasize) × (BitVec esize)) )
  (V_set d datasize result)

/-- Type quantifiers: k_accumulate : Bool, d : Nat, datasize : Int, elements : Int, esize : Int, k_is_unsigned : Bool, n : Nat, k_round : Bool, shift : Int, 0 ≤ n ∧ n ≤ 31 ∧ 0 ≤ d ∧ d ≤ 31 -/
def execute_aarch64_instrs_vector_shift_right_sisd (accumulate : Bool) (d : Nat) (datasize : Int) (elements : Int) (esize : Int) (n : Nat) (round : Bool) (shift : Int) (is_unsigned : Bool) : SailM Unit := do
  (CheckFPAdvSIMDEnabled64 ())
  sail_assert (((((datasize == 8) || (datasize == 16)) || (datasize == 32)) || (datasize == 64)) || (datasize == 128)) "src/instrs64.sail:49792.56-49792.57"
  let operand ← (( do (V_read n datasize) ) : SailM (BitVec datasize) )
  let result ← (( do (undefined_bitvector datasize) ) : SailM (BitVec datasize) )
  let element ← (( do (undefined_int ()) ) : SailM Int )
  let operand2 ← (( do
    if (accumulate : Bool)
    then (V_read d datasize)
    else (pure (Zeros (n := datasize))) ) : SailM (BitVec datasize) )
  let (element, result) ← (( do
    let loop_e_lower := 0
    let loop_e_upper := (elements -i 1)
    let mut loop_vars := (element, result)
    for e in [loop_e_lower:loop_e_upper:1]i do
      let (element, result) := loop_vars
      loop_vars ← do
        sail_assert (esize ≥b 0) "src/instrs64.sail:49799.38-49799.39"
        sail_assert (((e *i esize) ≤b (((e *i esize) +i esize) -i 1)) || ((! ((e ≥b 0) && (((e +i 1) *i esize) ≤b datasize))) || (! (((((datasize == 8) || (datasize == 16)) || (datasize == 32)) || (datasize == 64)) || (datasize == 128))))) "src/instrs64.sail:49800.179-49800.180"
        let element ← do (RShr (← (asl_Int (← (Elem_read operand e esize)) is_unsigned)) shift round)
        let result ← do (Elem_set result e esize ((← (Elem_read operand2 e esize)) + (integer_subrange element (esize -i 1) 0)))
        (pure (element, result))
    (pure loop_vars) ) : SailM (Int × (BitVec datasize)) )
  (V_set d datasize result)

/-- Type quantifiers: d : Nat, datasize : Nat, esize : Nat, idxdsize : Nat, index : Int, n : Nat, 0 ≤ n ∧ n ≤ 31 ∧ List.elem idxdsize [64, 128] ∧ List.elem esize [8, 16, 32, 64] ∧ List.elem datasize [32, 64] ∧ 0 ≤ d ∧ d ≤ 31 -/
def execute_aarch64_instrs_vector_transfer_integer_move_unsigned (d : Nat) (datasize : Nat) (esize : Nat) (idxdsize : Nat) (index : Int) (n : Nat) : SailM Unit := do
  let _ ← (( do
    if ((index == 0) : Bool)
    then (CheckFPEnabled64 ())
    else (CheckFPAdvSIMDEnabled64 ()) ) : SailM Unit )
  let operand ← (( do (V_read n idxdsize) ) : SailM (BitVec idxdsize) )
  sail_assert (datasize ≥b esize) "src/instrs64.sail:52593.42-52593.43"
  (X_set d datasize (Sail.BitVec.zeroExtend (← (Elem_read operand index esize)) datasize))

/-- Type quantifiers: d : Nat, m : Nat, n : Nat, 0 ≤ n ∧ n ≤ 31 ∧ 0 ≤ m ∧ m ≤ 31 ∧ 0 ≤ d ∧ d ≤ 31 -/
def execute_aarch64_instrs_vector_crypto_sha3_xar (d : Nat) (imm6 : (BitVec 6)) (m : Nat) (n : Nat) : SailM Unit := do
  (AArch64_CheckFPAdvSIMDEnabled ())
  let Vm ← (( do (V_read m 128) ) : SailM (BitVec 128) )
  let Vn ← (( do (V_read n 128) ) : SailM (BitVec 128) )
  let tmp : (BitVec 128) := (Vn ^^^ Vm)
  (V_set d 128 ((ROR (Sail.BitVec.extractLsb tmp 127 64) (BitVec.toNat imm6)) +++ (ROR (Sail.BitVec.extractLsb tmp 63 0) (BitVec.toNat imm6))))

