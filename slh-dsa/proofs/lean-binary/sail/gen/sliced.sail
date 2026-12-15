/// When we have sizeof('n) where x : int('n), we can remove that sizeof
/// by rewriting it to __size(x).
val __id = pure {systemverilog: "id"}: forall ('n : Int). int('n) -> int('n)

$[complete]
function __id x = x

val bitvector_length = pure {ocaml: "length_bits", interpreter: "length_bits", coq: "length_mword", lean: "Sail.BitVec.length", _: "length"}: forall ('n : Int).
  bitvector('n) -> int('n)

overload __size = {__id}

overload __size = {__id, bitvector_length}

val lteq_int = pure {coq: "Z.leb", lean: "_lean_le", _: "lteq"}: forall ('n : Int) ('m : Int).
  (int('n), int('m)) -> bool('n <= 'm)

val gteq_int = pure {coq: "Z.geb", lean: "_lean_ge", _: "gteq"}: forall ('n : Int) ('m : Int).
  (int('n), int('m)) -> bool('n >= 'm)

val lt_int = pure {coq: "Z.ltb", lean: "_lean_lt", _: "lt"}: forall ('n : Int) ('m : Int).
  (int('n), int('m)) -> bool('n < 'm)

val gt_int = pure {coq: "Z.gtb", lean: "_lean_gt", _: "gt"}: forall ('n : Int) ('m : Int).
  (int('n), int('m)) -> bool('n > 'm)

val not_bool = pure {coq: "negb", lean: "_lean_not", _: "not"}: forall ('p : Bool).
  bool('p) -> bool(not('p))

val and_bool = pure {coq: "andb", lean: "_lean_and", _: "and_bool"}: forall ('p : Bool) ('q : Bool).
  (bool('p), bool('q)) -> bool(('p & 'q))

val or_bool = pure {coq: "orb", lean: "_lean_or", _: "or_bool"}: forall ('p : Bool) ('q : Bool).
  (bool('p), bool('q)) -> bool(('p | 'q))

val add_atom = pure {lem: "integerAdd", coq: "Z.add", lean: "_lean_addi", _: "add_int"}: forall ('n : Int) ('m : Int).
  (int('n), int('m)) -> int('n + 'm)

val sub_atom = pure {lem: "integerMinus", coq: "Z.sub", lean: "_lean_subi", _: "sub_int"}: forall ('n : Int) ('m : Int).
  (int('n), int('m)) -> int('n - 'm)

val negate_atom = pure {ocaml: "negate", interpreter: "negate", lem: "integerNegate", coq: "Z.opp", lean: "Neg.neg", _: "neg_int"}: forall ('n : Int).
  int('n) -> int(- 'n)

val mult_atom = pure {ocaml: "mult", interpreter: "mult", lem: "integerMult", coq: "Z.mul", lean: "_lean_muli", _: "mult_int"}: forall ('n : Int) ('m : Int).
  (int('n), int('m)) -> int('n * 'm)

/*! Euclidean division */
val ediv_int = pure {lem: "integerDiv", coq: "e_div", lean: "Int.ediv", _: "ediv_int"}: forall ('n : Int) ('m : Int).
  (int('n), int('m)) -> int(div('n, 'm))

val abs_int_atom = pure {lem: "integerAbs", coq: "Z.abs", lean: "Int.natAbs", _: "abs_int"}: forall ('n : Int).
  int('n) -> int(abs('n))

/*!
We have special support for raising values to the power of two. Any Sail expression `2 ^ x` will be compiled to this builtin.
*/
val pow2 = pure {lean: "_lean_pow2i", _: "pow2"}: forall ('n : Int).
  int('n) -> int(2 ^ 'n)

val pow2 = pure {_: "pow2"}: forall ('n : Int), 'n >= 0. int('n) -> int(2 ^ 'n)

$[never_fold]
val internal_pick = monadic {_: "internal_pick"}: forall ('a : Type).
  list('a) -> 'a

$[never_fold]
val undefined_bool = monadic {_: "undefined_bool"}: unit -> bool

$[never_fold]
val undefined_int = monadic {_: "undefined_int"}: unit -> int

$[never_fold]
val undefined_vector = monadic {_: "undefined_vector"}: forall ('n : Int) ('a : Type).
  (int('n), 'a) -> vector('n, 'a)

$[never_fold]
val undefined_bitvector = monadic {_: "undefined_bitvector"}: forall ('n : Int).
  int('n) -> bitvector('n)

default Order dec

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/smt.sail

val abs_int_plain = pure {smt: "abs", lem: "integerAbs", coq: "Z.abs", lean: "Sail.Int.intAbs", _: "abs_int"}: int -> int

overload abs_int = {abs_int_atom}

overload abs_int = {abs_int_plain}

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/smt.sail

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/flow.sail

val eq_int = pure {lem: "eq", coq: "Z.eqb", lean: "_lean_beq", _: "eq_int"}: forall ('n : Int) ('m : Int).
  (int('n), int('m)) -> bool('n == 'm)

val eq_bool = pure {lem: "eq", coq: "Bool.eqb", lean: "_lean_beq", _: "eq_bool"}: (bool, bool) -> bool

val neq_int = pure {lem: "neq", lean: "_lean_bne"}: forall ('n : Int) ('m : Int).
  (int('n), int('m)) -> bool('n != 'm)

$[complete]
function neq_int (x, y) = not_bool(eq_int(x, y))

val eq_any = pure {ocaml: "(fun (x, y) -> x = y)", interpreter: "eq_anything", lem: "eq", coq: "generic_eq", lean: "BEq.beq", c: "eq_anything"}: forall ('a : Type).
  ('a, 'a) -> bool

val eq_bits = pure {ocaml: "eq_list", interpreter: "eq_list", lem: "eq_vec", coq: "eq_vec", lean: "_lean_beq", _: "eq_bits"}: forall ('n : Int).
  (bitvector('n), bitvector('n)) -> bool

/*!
converts a bit vector of length $n$ to an integer in the range $0$ to $2^n - 1$.
 */
val unsigned = pure {ocaml: "uint", lem: "uint", interpreter: "uint", coq: "uint", lean: "BitVec.toNatInt", _: "sail_unsigned"}: forall ('n : Int).
  bitvector('n) -> range(0, 2 ^ 'n - 1)

val eq_string = pure {lem: "eq", coq: "generic_eq", lean: "_lean_beq", _: "eq_string"}: (string, string) -> bool

overload operator == = {eq_int, eq_bool}

overload operator == = {eq_bits}

overload operator == = {eq_string}

overload operator == = {eq_any}

val neq_any = pure {lem: "neq", coq: "generic_neq", lean: "bne"}: forall ('a : Type).
  ('a, 'a) -> bool

$[complete]
function neq_any (x, y) = not_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(x, y))

val neq_bits = pure {lem: "neq_vec", coq: "neq_vec", c: "neq_bits", cpp: "neq_bits", lean: "_lean_bne"}: forall ('n : Int).
  (bitvector('n), bitvector('n)) -> bool

$[complete]
function neq_bits (x, y) = not_bool(eq_bits(x, y))

overload operator != = {neq_int}

overload operator != = {neq_bits}

overload operator != = {neq_any}

val or_vec = pure {lem: "or_vec", coq: "or_vec", lean: "_lean_bvor", _: "or_bits"}: forall ('n : Int).
  (bitvector('n), bitvector('n)) -> bitvector('n)

overload operator | = {or_bool}

overload operator | = {or_vec}

val and_vec = pure {lem: "and_vec", coq: "and_vec", lean: "_lean_bvand", _: "and_bits"}: forall ('n : Int).
  (bitvector('n), bitvector('n)) -> bitvector('n)

overload operator & = {and_bool}

overload operator & = {and_vec}

val lteq_real = pure {_: "lteq_real"}: (real, real) -> bool

overload operator <= = {lteq_int}

overload operator <= = {lteq_real}

overload operator < = {lt_int}

overload operator >= = {gteq_int}

overload operator > = {gt_int}

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/flow.sail

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/arith.sail

val add_int = pure {lem: "integerAdd", coq: "Z.add", lean: "_lean_addi", _: "add_int"}: (int, int) -> int

val add_bits = pure {lem: "add_vec", coq: "add_vec", lean: "_lean_add", _: "add_bits"}: forall ('n : Int).
  (bitvector('n), bitvector('n)) -> bitvector('n)

val add_bits_int = pure {lem: "add_vec_int", coq: "add_vec_int", lean: "BitVec.addInt", _: "add_bits_int"}: forall ('n : Int).
  (bitvector('n), int) -> bitvector('n)

overload operator + = {add_atom, add_int}

overload operator + = {add_bits, add_bits_int}

val sub_int = pure {lem: "integerMinus", coq: "Z.sub", lean: "_lean_subi", _: "sub_int"}: (int, int) -> int

val sub_bits = pure {lem: "sub_vec", coq: "sub_vec", lean: "_lean_sub", _: "sub_bits"}: forall ('n : Int).
  (bitvector('n), bitvector('n)) -> bitvector('n)

val sub_bits_int = pure {lem: "sub_vec_int", coq: "sub_vec_int", lean: "BitVec.subInt", _: "sub_bits_int"}: forall ('n : Int).
  (bitvector('n), int) -> bitvector('n)

val sub_bits_int = pure {c: "sub_bits_int", lean: "BitVec.subInt", _: "sub_vec_int"}: forall ('n : Int), 'n > 0.
  (bitvector('n), int) -> bitvector('n)

overload operator - = {sub_atom, sub_int}

overload operator - = {sub_bits, sub_bits_int}

overload operator - = {sub_bits, sub_bits_int}

val negate_int = pure {ocaml: "negate", interpreter: "negate", lem: "integerNegate", coq: "Z.opp", lean: "Neg.neg", _: "neg_int"}: int -> int

overload negate = {negate_atom, negate_int}

val mult_int = pure {ocaml: "mult", interpreter: "mult", lem: "integerMult", coq: "Z.mul", lean: "_lean_muli", _: "mult_int"}: (int, int) -> int

overload operator * = {mult_atom, mult_int}

$[sv_module { "stderr" = true }]
val prerr_int = pure {_: "prerr_int"}: (string, int) -> unit

/*!
A common idiom in asl is to take two bits of an opcode and convert in into a variable like
```
let elsize = shl_int(8, UInt(size))
```
THIS ensures that in this case the typechecker knows that the end result will be a value in the set `{8, 16, 32, 64}`

Similarly, we define shifts of 32 and 1 (i.e., powers of two).

The most general shift operations also allow negative shifts which go in the opposite direction, for compatibility with ASL.
*/
val _shl8 = pure {c: "shl_mach_int", cpp: "shl_mach_int", lean: "Int.shiftl", _: "shl_int"}: forall ('n : Int), (0 <= 'n & 'n <= 3).
  (int(8), int('n)) -> {8, 16, 32, 64}

val _shl32 = pure {c: "shl_mach_int", cpp: "shl_mach_int", lean: "Int.shiftl", _: "shl_int"}: forall ('n : Int), 'n in {0, 1}.
  (int(32), int('n)) -> {32, 64}

val _shl1 = pure {c: "shl_mach_int", cpp: "shl_mach_int", lean: "Int.shiftl", _: "shl_int"}: forall ('n : Int), (0 <= 'n & 'n <= 3).
  (int(1), int('n)) -> {1, 2, 4, 8}

val _shl_int = pure {lean: "Int.shiftl", _: "shl_int"}: forall ('n : Int), 0 <= 'n.
  (int, int('n)) -> int

val _shr32 = pure {c: "shr_mach_int", cpp: "shr_mach_int", lean: "Int.shiftr", _: "shr_int"}: forall ('n : Int), (0 <= 'n & 'n <= 31).
  (int('n), int(1)) -> {('m : Int), (0 <= 'm & 'm <= 15). int('m)}

val _shr_int = pure {lean: "Int.shiftr", _: "shr_int"}: forall ('n : Int), 0 <= 'n.
  (int, int('n)) -> int

val _shl_int_general : (int, int) -> int

$[complete]
function _shl_int_general (m : int, n : int) = if $[overloaded { "name" = ">=", "is_infix" = true }] gteq_int(n, 0) then
  _shl_int(m, n)
else
  _shr_int(m, $[overloaded { "name" = "negate", "is_infix" = false }] negate_atom(n))

val _shr_int_general : (int, int) -> int

$[complete]
function _shr_int_general (m : int, n : int) = if $[overloaded { "name" = ">=", "is_infix" = true }] gteq_int(n, 0) then
  _shr_int(m, n)
else
  _shl_int(m, $[overloaded { "name" = "negate", "is_infix" = false }] negate_atom(n))

overload shl_int = {_shl1, _shl8, _shl32, _shl_int, _shl_int_general}

overload shr_int = {_shr32, _shr_int, _shr_int_general}

/*! Truncating division (rounds towards zero) */
val tdiv_int = pure {coq: "Z.quot", lean: "Int.tdiv", _: "tdiv_int"}: (int, int) -> int

/*! Remainder for truncating division (has sign of dividend) */
val _tmod_int = pure {coq: "Z.rem", lean: "Int.tmod", _: "tmod_int"}: (int, int) -> int

/*! If we know the second argument is positive, we know the result is positive */
val _tmod_int_positive = pure {coq: "Z.rem", lean: "Int.tmod", _: "tmod_int"}: forall ('n : Int), 'n >= 1.
  (int, int('n)) -> nat

overload tmod_int = {_tmod_int_positive, _tmod_int}

$c_reserved fdiv_int

val fdiv_int : (int, int) -> int

$[complete]
function fdiv_int (n : int, m : int) = {
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "<", "is_infix" = true }] lt_int(n, 0), $[overloaded { "name" = ">", "is_infix" = true }] gt_int(m, 0)) then {
        $[overloaded { "name" = "-", "is_infix" = true }] sub_atom(tdiv_int($[overloaded { "name" = "+", "is_infix" = true }] add_atom(n, 1), m), 1)
    } else if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = ">", "is_infix" = true }] gt_int(n, 0), $[overloaded { "name" = "<", "is_infix" = true }] lt_int(m, 0)) then {
        $[overloaded { "name" = "-", "is_infix" = true }] sub_atom(tdiv_int($[overloaded { "name" = "-", "is_infix" = true }] sub_atom(n, 1), m), 1)
    } else {
        tdiv_int(n, m)
    }
}

$c_reserved fmod_int

val fmod_int : (int, int) -> int

$[complete]
function fmod_int (n : int, m : int) = {
    $[overloaded { "name" = "-", "is_infix" = true }] sub_atom(n, $[overloaded { "name" = "*", "is_infix" = true }] mult_atom(m, fdiv_int(n, m)))
}

val min_int = pure {lem: "integerMin", coq: "Z.min", lean: "Min.min", _: "min_int"}: forall ('x : Int) ('y : Int).
  (int('x), int('y)) -> {('z : Int), ('x < 'y & 'z == 'x | 'x >= 'y & 'z == 'y). int('z)}

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/arith.sail

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/vector_dec.sail

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/vector.sail

type bits('n: Int) = bitvector('n)

overload length = {bitvector_length}

$[sv_module { "stderr" = true }]
val prerr_bits = pure {_: "prerr_bits"}: forall ('n : Int).
  (string, bitvector('n)) -> unit

val sail_zero_extend = pure {lean: "Sail.BitVec.zeroExtend", _: "zero_extend"}: forall ('n : Int) ('m : Int), 'm >= 'n.
  (bitvector('n), int('m)) -> bitvector('m)

/*!
THIS`(v, n)` truncates `v`, keeping only the _least_ significant `n` bits.
 */
val truncate = pure {ocaml: "vector_truncate", interpreter: "vector_truncate", lem: "vector_truncate", coq: "vector_truncate", lean: "Sail.BitVec.truncate", _: "sail_truncate"}: forall ('m : Int) ('n : Int), ('m >= 0 & 'm <= 'n).
  (bitvector('n), int('m)) -> bitvector('m)

val sail_mask : forall ('len : Int) ('v : Int), ('len >= 0 & 'v >= 0).
  (int('len), bitvector('v)) -> bitvector('len)

$[complete]
function sail_mask (len, v) = if $[overloaded { "name" = "<=", "is_infix" = true }] lteq_int(len, $[overloaded { "name" = "length", "is_infix" = false }] bitvector_length(v)) then
  truncate(v, len)
else
  sail_zero_extend(v, len)

val pow_real = pure {_: "real_power"}: (real, int) -> real

overload operator ^ = {sail_mask}

overload operator ^ = {pow_real}

infix 8 =^

overload operator =^ = {sail_mask}

val bitvector_concat = pure {lem: "concat_vec", coq: "concat_vec", lean: "_lean_app", _: "append"}: forall ('n : Int) ('m : Int).
  (bitvector('n), bitvector('m)) -> bitvector('n + 'm)

overload append = {bitvector_concat}

val bitvector_access = pure {ocaml: "access", interpreter: "access", lem: "access_vec_dec", coq: "access_vec_dec", lean: "BitVec.access", _: "bitvector_access"}: forall ('n : Int) ('m : Int), (0 <= 'm & 'm < 'n).
  (bitvector('n), int('m)) -> bitvector(1)

val plain_vector_access = pure {ocaml: "access_list", interpreter: "access", lem: "access_list_dec", coq: "vec_access_dec", lean: "GetElem?.getElem!", _: "vector_access"}: forall ('n : Int) ('m : Int) ('a : Type), (0 <= 'm & 'm < 'n).
  (vector('n, 'a), int('m)) -> 'a

val array_access = pure {ocaml: "access", interpreter: "access", lem: "access_list_inc", coq: "vec_access_inc", lean: "GetElem?.getElem!", c: "vector_access"}: forall ('n : Int) ('m : Int) ('a : Type), (0 <= 'm & 'm < 'n).
  (vector('n, 'a), int('m)) -> 'a

val get_slice_int = pure {_: "get_slice_int"}: forall ('w : Int).
  (int('w), int, int) -> bitvector('w)

val integer_subrange : forall ('hi : Int) ('lo : Int), 'lo <= 'hi.
  (int, int('hi), int('lo)) -> bitvector('hi - 'lo + 1)

$[complete]
function integer_subrange (i, hi, lo) = get_slice_int($[overloaded { "name" = "+", "is_infix" = true }] add_atom($[overloaded { "name" = "-", "is_infix" = true }] sub_atom(hi, lo), 1), i, lo)

val integer_access : forall ('n : Int). (int, int('n)) -> bitvector(1)

$[complete]
function integer_access (i, n) = $[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(integer_subrange(i, n, n), 0)

overload vector_access = {bitvector_access, plain_vector_access}

overload vector_access = {integer_access}

overload vector_access = {array_access}

val bitvector_update = pure {ocaml: "update", interpreter: "update", lem: "update_vec_dec", coq: "update_vec_dec", lean: "BitVec.update", _: "vector_update"}: forall ('n : Int) ('m : Int), (0 <= 'm & 'm < 'n).
  (bitvector('n), int('m), bitvector(1)) -> bitvector('n)

val plain_vector_update = pure {ocaml: "update_list", interpreter: "update", lem: "update_list_dec", coq: "vec_update_dec", lean: "vectorUpdate", _: "vector_update"}: forall ('n : Int) ('m : Int) ('a : Type), (0 <= 'm & 'm < 'n).
  (vector('n, 'a), int('m), 'a) -> vector('n, 'a)

val array_update = pure {ocaml: "update", interpreter: "update", lem: "update_list_inc", coq: "vec_update_inc", lean: "BitVec.update", c: "vector_update"}: forall ('n : Int) ('m : Int) ('a : Type), (0 <= 'm & 'm < 'n).
  (vector('n, 'a), int('m), 'a) -> vector('n, 'a)

overload vector_update = {bitvector_update, plain_vector_update}

overload vector_update = {array_update}

val not_vec = pure {lem: "not_vec", coq: "not_vec", lean: "Complement.complement", _: "not_bits"}: forall ('n : Int).
  bitvector('n) -> bitvector('n)

val xor_vec = pure {lem: "xor_vec", coq: "xor_vec", lean: "_lean_bvxor", _: "xor_bits"}: forall ('n : Int).
  (bitvector('n), bitvector('n)) -> bitvector('n)

val subrange_bits = pure {ocaml: "subrange", interpreter: "subrange", lem: "subrange_vec_dec", coq: "subrange_vec_dec", lean: "Sail.BitVec.extractLsb", _: "vector_subrange"}: forall ('n : Int) ('m : Int) ('o : Int), (0 <= 'o & 'o <= 'm & 'm < 'n).
  (bitvector('n), int('m), int('o)) -> bitvector('m - 'o + 1)

overload vector_subrange = {subrange_bits}

overload vector_subrange = {integer_subrange}

val update_subrange_bits = pure {ocaml: "update_subrange", interpreter: "update_subrange", lem: "update_subrange_vec_dec", coq: "update_subrange_vec_dec", lean: "Sail.BitVec.updateSubrange", _: "vector_update_subrange"}: forall ('n : Int) ('m : Int) ('o : Int), (0 <= 'o & 'o <= 'm & 'm < 'n).
  (bitvector('n), int('m), int('o), bitvector('m - ('o - 1))) -> bitvector('n)

val set_slice_int = pure {_: "set_slice_int"}: forall ('w : Int).
  (int('w), int, int, bitvector('w)) -> int

val integer_update_subrange : forall ('m : Int) ('o : Int), (0 <= 'o & 'o <= 'm).
  (int, int('m), int('o), bitvector('m - 'o + 1)) -> int

$[complete]
function integer_update_subrange (i, hi, lo, x) = set_slice_int($[overloaded { "name" = "+", "is_infix" = true }] add_atom($[overloaded { "name" = "-", "is_infix" = true }] sub_atom(hi, lo), 1), i, lo, x)

overload vector_update_subrange = {update_subrange_bits}

overload vector_update_subrange = {integer_update_subrange}

val sail_shiftleft = pure {lean: "_lean_shiftl", _: "shiftl"}: forall ('n : Int).
  (bitvector('n), int) -> bitvector('n)

val sail_shiftright = pure {lean: "_lean_shiftr", _: "shiftr"}: forall ('n : Int).
  (bitvector('n), int) -> bitvector('n)

val sail_arith_shiftright = pure {lean: "BitVec.sshiftRight", _: "arith_shiftr"}: forall ('n : Int).
  (bitvector('n), int) -> bitvector('n)

val sail_zeros = pure {lean: "BitVec.zero", _: "zeros"}: forall ('n : Int), 'n >= 0.
  int('n) -> bitvector('n)

val sail_ones = pure {interpreter: "ones", ocaml: "ones"}: forall ('n : Int), 'n >= 0.
  int('n) -> bitvector('n)

$[complete]
function sail_ones n = not_vec(sail_zeros(n))

val slice = pure {lean: "BitVec.slice", _: "slice"}: forall ('n : Int) ('m : Int) ('o : Int), (0 <= 'm & 0 <= 'n).
  (bitvector('m), int('o), int('n)) -> bitvector('n)

val replicate_bits = pure {lean: "BitVec.replicateBits", _: "replicate_bits"}: forall ('n : Int) ('m : Int), 'm >= 0.
  (bitvector('n), int('m)) -> bitvector('n * 'm)

val set_slice_bits = pure {_: "set_slice"}: forall ('n : Int) ('m : Int).
  (implicit('n), int('m), bitvector('n), int, bitvector('m)) -> bitvector('n)

/*!
converts a bit vector of length $n$ to an integer in the range $-2^{n-1}$ to $2^{n-1} - 1$ using twos-complement.
 */
val signed = pure {ocaml: "sint", lem: "sint", interpreter: "sint", coq: "sint", lean: "BitVec.toInt", _: "sail_signed"}: forall ('n : Int), 'n > 0.
  bitvector('n) -> range(- (2 ^ ('n - 1)), 2 ^ ('n - 1) - 1)

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/vector.sail

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/vector_dec.sail

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/string.sail

$[sv_module { "stdout" = true }]
val print_endline = pure {_: "print_endline"}: string -> unit

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/string.sail

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/real.sail

val abs_real = pure {_: "abs_real"}: real -> real

val floor = pure {_: "round_down"}: real -> int

val ceil = pure {_: "round_up"}: real -> int

val to_real = pure {_: "to_real"}: int -> real

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/real.sail

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/reverse_endianness.sail

val reverse_endianness : forall ('n : Int), 'n in {8, 16, 32, 64, 128}.
  bitvector('n) -> bitvector('n)

$[complete]
function reverse_endianness xs = {
    let len = $[overloaded { "name" = "length", "is_infix" = false }] bitvector_length(xs);
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_int(len, 8) then {
        xs
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_int(len, 16) then {
        $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 7, 0), $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 15, 8))
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_int(len, 32) then {
        $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 7, 0), $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 15, 8), $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 23, 16), $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 31, 24))))
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_int(len, 64) then {
        $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 7, 0), $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 15, 8), $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 23, 16), $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 31, 24), $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 39, 32), $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 47, 40), $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 55, 48), $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 63, 56))))))))
    } else {
        $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 7, 0), $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 15, 8), $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 23, 16), $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 31, 24), $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 39, 32), $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 47, 40), $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 55, 48), $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 63, 56), $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 71, 64), $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 79, 72), $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 87, 80), $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 95, 88), $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 103, 96), $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 111, 104), $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 119, 112), $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(xs, 127, 120))))))))))))))))
    }
}

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/reverse_endianness.sail

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/option.sail

$sail_internal 

union option ('a: Type) = {Some : 'a, None : unit}

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/option.sail

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/mono_rewrites.sail

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/mono_rewrites.sail

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface.sail

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/read_write.sail

$sail_internal 

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/read_write_v1.sail

$sail_internal 

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/common.sail

$sail_internal 

$target_set emulator_or_isla isla c cpp ocaml interpreter systemverilog

$target_set emulator c cpp ocaml interpreter systemverilog

$target_set prover lem coq lean

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/result.sail

$sail_internal 

$option -lem_extern_type result

$option -coq_extern_type result

$option -lean_extern_type result

union result ('a: Type, 'b: Type) = {Ok : 'a, Err : 'b}

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/result.sail

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/emulator_memory.sail

$sail_internal 

$[sv_function]
val __read_mem# = monadic {_: "emulator_read_mem"}: forall ('n : Int) ('addrsize : Int), ('n >= 0 & 'addrsize in {32, 64}).
  (int('addrsize), bitvector('addrsize), int('n)) -> bitvector(8 * 'n)

val read_mem# : forall ('a : Type) ('n : Int) ('addrsize : Int), ('n >= 0 & 'addrsize in {32, 64}).
  ('a, int('addrsize), bitvector('addrsize), int('n)) -> bitvector(8 * 'n)

$[complete]
function read_mem# (_, addrsize, addr, n) = __read_mem#(addrsize, addr, n)

$[sv_function]
val __read_mem_ifetch# = monadic {_: "emulator_read_mem_ifetch"}: forall ('n : Int) ('addrsize : Int), ('n >= 0 & 'addrsize in {32, 64}).
  (int('addrsize), bitvector('addrsize), int('n)) -> bitvector(8 * 'n)

val read_mem_ifetch# : forall ('a : Type) ('n : Int) ('addrsize : Int), ('n >= 0 & 'addrsize in {32, 64}).
  ('a, int('addrsize), bitvector('addrsize), int('n)) -> bitvector(8 * 'n)

$[complete]
function read_mem_ifetch# (_, addrsize, addr, n) = __read_mem_ifetch#(addrsize, addr, n)

$[sv_function]
val __read_mem_exclusive# = monadic {_: "emulator_read_mem_exclusive"}: forall ('n : Int) ('addrsize : Int), ('n >= 0 & 'addrsize in {32, 64}).
  (int('addrsize), bitvector('addrsize), int('n)) -> bitvector(8 * 'n)

val read_mem_exclusive# : forall ('a : Type) ('n : Int) ('addrsize : Int), ('n >= 0 & 'addrsize in {32, 64}).
  ('a, int('addrsize), bitvector('addrsize), int('n)) -> bitvector(8 * 'n)

$[complete]
function read_mem_exclusive# (_, addrsize, addr, n) = __read_mem_exclusive#(addrsize, addr, n)

$[sv_module { "writes_memory" = true }]
val __write_mem# = monadic {_: "emulator_write_mem"}: forall ('n : Int) ('addrsize : Int), ('n > 0 & 'addrsize in {32, 64}).
  (int('addrsize), bitvector('addrsize), int('n), bitvector(8 * 'n)) -> bool

val write_mem# : forall ('a : Type) ('n : Int) ('addrsize : Int), ('n > 0 & 'addrsize in {32, 64}).
  ('a, int('addrsize), bitvector('addrsize), int('n), bitvector(8 * 'n)) -> bool

$[complete]
function write_mem# (_, addrsize, addr, n, value) = __write_mem#(addrsize, addr, n, value)

$[sv_module { "writes_memory" = true }]
val __write_mem_exclusive# = monadic {_: "emulator_write_mem_exclusive"}: forall ('n : Int) ('addrsize : Int), ('n > 0 & 'addrsize in {32, 64}).
  (int('addrsize), bitvector('addrsize), int('n), bitvector(8 * 'n)) -> bool

val write_mem_exclusive# : forall ('a : Type) ('n : Int) ('addrsize : Int), ('n > 0 & 'addrsize in {32, 64}).
  ('a, int('addrsize), bitvector('addrsize), int('n), bitvector(8 * 'n)) -> bool

$[complete]
function write_mem_exclusive# (_, addrsize, addr, n, value) = __write_mem_exclusive#(addrsize, addr, n, value)

$[sv_function]
val read_tag# = monadic {_: "emulator_read_tag"}: forall ('addrsize : Int), 'addrsize in {32, 64}.
  (int('addrsize), bitvector('addrsize)) -> bool

$[sv_module { "writes_memory" = true }]
val write_tag# = monadic {_: "emulator_write_tag"}: forall ('addrsize : Int), 'addrsize in {32, 64}.
  (int('addrsize), bitvector('addrsize), bool) -> unit

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/emulator_memory.sail

/*! For keeping track of control dependencies, when we take a branch
  we announce the address we are branching to. */
val sail_branch_announce : forall ('addrsize : Int), 'addrsize in {32, 64}.
  (int('addrsize), bitvector('addrsize)) -> unit

$[complete]
function sail_branch_announce (_, _) = ()

val __monomorphize : forall ('n : Int), 'n >= 0. bitvector('n) -> bitvector('n)

$[complete]
function __monomorphize bv = bv

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/common.sail

$option -lem_extern_type Access_variety

$option -coq_extern_type Access_variety

$option -lean_extern_type Access_variety

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum Access_variety = {AV_plain, AV_exclusive, AV_atomic_rmw}

$option -lem_extern_type Access_strength

$option -coq_extern_type Access_strength

$option -lean_extern_type Access_strength

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum Access_strength = {AS_normal, AS_rel_or_acq, AS_acq_rcpc}

$option -lem_extern_type Explicit_access_kind

$option -coq_extern_type Explicit_access_kind

$option -lean_extern_type Explicit_access_kind

$[undefined_gen "skip"]
struct Explicit_access_kind = {
  variety : Access_variety,
  strength : Access_strength
}

$option -lem_extern_type Access_kind

$option -coq_extern_type Access_kind

$option -lean_extern_type Access_kind

union Access_kind ('arch_ak: Type) = {
  AK_explicit : Explicit_access_kind,
  AK_ifetch : unit,
  AK_ttw : unit,
  AK_arch : 'arch_ak
}

$option -lem_extern_type Mem_read_request

$option -coq_extern_type Mem_read_request

$option -lean_extern_type Mem_read_request

$[undefined_gen "forbid"]
struct Mem_read_request ('n: Int, 'vasize: Int, 'pa: Type, 'ts: Type, 'arch_ak: Type) constraint ('n > 0 & 'vasize >= 0) = {
  access_kind : Access_kind('arch_ak),
  va : option(bits('vasize)),
  pa : 'pa,
  translation : 'ts,
  size : int('n),
  tag : bool
}

val mem_read_request_is_exclusive : forall ('n : Int) ('vasize : Int) ('pa : Type) ('translation_summary : Type) ('arch_ak : Type), ('n > 0 & 'vasize > 0).
  Mem_read_request('n, 'vasize, 'pa, 'translation_summary, 'arch_ak) -> bool

$[complete]
function mem_read_request_is_exclusive request = {
    $[complete] match request.access_kind {
      AK_explicit(eak) => $[complete] match eak.variety {
        AV_exclusive => true,
        _ => false
      },
      _ => false
    }
}

val mem_read_request_is_ifetch : forall ('n : Int) ('vasize : Int) ('pa : Type) ('translation_summary : Type) ('arch_ak : Type), ('n > 0 & 'vasize > 0).
  Mem_read_request('n, 'vasize, 'pa, 'translation_summary, 'arch_ak) -> bool

$[complete]
function mem_read_request_is_ifetch request = {
    $[complete] match request.access_kind {
      AK_ifetch(()) => true,
      _ => false
    }
}

let __monomorphize_reads : bool = false

let __monomorphize_writes : bool = false

$option -lem_extern_type Mem_write_request

$option -coq_extern_type Mem_write_request

$option -lean_extern_type Mem_write_request

$[undefined_gen "forbid"]
struct Mem_write_request ('n: Int, 'vasize: Int, 'pa: Type, 'ts: Type, 'arch_ak: Type) constraint ('n > 0 & 'vasize >= 0) = {
  access_kind : Access_kind('arch_ak),
  va : option(bits('vasize)),
  pa : 'pa,
  translation : 'ts,
  size : int('n),
  value : option(bits(8 * 'n)),
  tag : option(bool)
}

val mem_write_request_is_exclusive : forall ('n : Int) ('vasize : Int) ('pa : Type) ('translation_summary : Type) ('arch_ak : Type), ('n > 0 & 'vasize > 0).
  Mem_write_request('n, 'vasize, 'pa, 'translation_summary, 'arch_ak) -> bool

$[complete]
function mem_write_request_is_exclusive request = {
    $[complete] match request.access_kind {
      AK_explicit(eak) => $[complete] match eak.variety {
        AV_exclusive => true,
        _ => false
      },
      _ => false
    }
}

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/read_write_v1.sail

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/read_write.sail

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/barrier.sail

$sail_internal 

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/common.sail

$sail_internal 

$target_set emulator_or_isla isla c cpp ocaml interpreter systemverilog

$target_set emulator c cpp ocaml interpreter systemverilog

$target_set prover lem coq lean

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/common.sail

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/barrier.sail

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface.sail

val implies : (bool, bool) -> bool

$[complete]
function implies (p, q) = $[overloaded { "name" = "|", "is_infix" = true }] or_bool(not_bool(p), q)

infixr 1 -->

overload operator --> = {implies}

val iff : (bool, bool) -> bool

$[complete]
function iff (p, q) = $[overloaded { "name" = "&", "is_infix" = true }] and_bool(implies(p, q), implies(q, p))

infix 1 <-->

overload operator <--> = {iff}

val min_real : (real, real) -> real

$[complete]
function min_real (n, m) = if $[overloaded { "name" = "<=", "is_infix" = true }] lteq_real(n, m) then
  n
else
  m

overload Min = {min_int, min_real}

val max_int = pure {lem: "integerMax", coq: "Z.max", lean: "Max.max", _: "max_int"}: forall ('x : Int) ('y : Int).
  (int('x), int('y)) -> {('z : Int), ('x >= 'y & 'z == 'x | 'x < 'y & 'z == 'y). int('z)}

val max_int : forall ('n : Int) ('m : Int).
  (int('n), int('m)) -> {('o : Int), ('n <= 'm & 'o == 'm | 'n > 'm & 'o == 'n). int('o)}

$[complete]
function max_int (n, m) = if $[overloaded { "name" = "<=", "is_infix" = true }] lteq_int(n, m) then
  m
else
  n

val max_real : (real, real) -> real

$[complete]
function max_real (n, m) = if $[overloaded { "name" = "<=", "is_infix" = true }] lteq_real(n, m) then
  m
else
  n

overload Max = {max_int, max_real}

overload Abs = {abs_int_atom, abs_int_plain, abs_real}

val ediv_nat = pure {ocaml: "quotient", interpreter: "quotient", lem: "integerDiv", c: "ediv_int", coq: "ZEuclid.div", lean: "Int.ediv"}: forall ('n : Int) ('m : Int), ('n >= 0 & 'm > 0).
  (int('n), int('m)) -> int(div('n, 'm))

val emod_nat = pure {ocaml: "modulus", interpreter: "modulus", lem: "integerMod", c: "emod_int", coq: "ZEuclid.modulo", lean: "Nat.mod"}: forall ('n : Int) ('m : Int), ('n >= 0 & 'm > 0).
  (int('n), int('m)) -> int(mod('n, 'm))

overload DIV = {ediv_nat, fdiv_int}

overload MOD = {emod_nat, fmod_int}

overload QUOT = {tdiv_int}

overload REM = {tmod_int}

overload Real = {to_real}

val UInt0 = pure {ocaml: "uint", lem: "uint", interpreter: "uint", c: "sail_unsigned", coq: "uint", lean: "BitVec.toNat"}: forall ('n : Int).
  bitvector('n) -> {('m : Int), (0 <= 'm & 'm < (2 ^ 'n)). int('m)}

val UInt1 = pure {coq: "uint"}: forall ('n : Int).
  (int('n), bitvector('n)) -> {('m : Int), (0 <= 'm & 'm < (2 ^ 'n)). int('m)}

$[complete]
function UInt1 (n, x) = unsigned(x)

overload UInt = {UInt0, UInt1}

val SInt0 = pure {c: "sail_signed", lean: "BitVec.toInt", _: "sint"}: forall ('n : Int), 'n > 0.
  bitvector('n) -> {('m : Int), ((- (2 ^ ('n - 1))) <= 'm & 'm < (2 ^ ('n - 1))). int('m)}

val SInt1 : forall ('n : Int), 'n > 0.
  (int('n), bitvector('n)) -> {('m : Int), ((- (2 ^ ('n - 1))) <= 'm & 'm < (2 ^ ('n - 1))). int('m)}

$[complete]
function SInt1 (n, x) = signed(x)

overload SInt = {SInt0, SInt1}

val Replicate__1 : forall ('n : Int) ('m : Int), ('n >= 0 & 'm > 0 & mod('n, 'm) == 0).
  (implicit('n), bitvector('m)) -> bitvector('n)

$[complete]
function Replicate__1 (n, x) = replicate_bits(x, ediv_int(n, $[overloaded { "name" = "__size", "is_infix" = false }] bitvector_length(x)))

overload Replicate = {replicate_bits, Replicate__1}

val Ones : forall ('n : Int), 'n >= 0. implicit('n) -> bitvector('n)

$[complete]
function Ones n = sail_ones(n)

val Zeros : forall ('n : Int), 'n >= 0. implicit('n) -> bitvector('n)

$[complete]
function Zeros n = sail_zeros(n)

val IsZero : forall ('n : Int), 'n >= 0. bitvector('n) -> bool

$[complete]
function IsZero x = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(x, sail_zeros($[overloaded { "name" = "__size", "is_infix" = false }] bitvector_length(x)))

val Bit : bitvector(1) -> bitvector(1)

$[complete]
function Bit b = $[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(b, 0)

overload AND = {and_vec}

overload OR = {or_vec}

overload EOR = {xor_vec}

val SignExtend0 = pure {_: "sign_extend"}: forall ('n : Int) ('m : Int), ('n > 0 & 'm >= 'n).
  (bitvector('n), int('m)) -> bitvector('m)

val SignExtend1 : forall ('n : Int) ('m : Int), ('n > 0 & 'm >= 'n).
  (implicit('m), bitvector('n)) -> bitvector('m)

$[complete]
function SignExtend1 (m, x) = SignExtend0(x, m)

overload SignExtend = {SignExtend0, SignExtend1}

val ZeroExtend0 = pure {lean: "Sail.BitVec.zeroExtend", _: "zero_extend"}: forall ('n : Int) ('m : Int), ('n >= 0 & 'm >= 'n).
  (bitvector('n), int('m)) -> bitvector('m)

val ZeroExtend1 : forall ('n : Int) ('m : Int), ('n >= 0 & 'm >= 'n).
  (implicit('m), bitvector('n)) -> bitvector('m)

$[complete]
function ZeroExtend1 (m, x) = ZeroExtend0(x, m)

overload ZeroExtend = {ZeroExtend0, ZeroExtend1}

val Slice_int : forall ('w : Int), 'w >= 0. (int, int, int('w)) -> bitvector('w)

$[complete]
function Slice_int (i, l, n) = get_slice_int(n, i, l)

overload Slice = {slice, Slice_int}

overload SetSlice = {set_slice_bits}

overload RoundDown = {floor}

overload RoundUp = {ceil}

val Align_int = pure {lem: "align_int"}: (int, int) -> int

$[complete]
function Align_int (x, y) = $[overloaded { "name" = "*", "is_infix" = true }] mult_atom($[overloaded { "name" = "DIV", "is_infix" = false }] fdiv_int(x, y), y)

val Align_bits = pure {lem: "align_bits"}: forall ('n : Int), 'n >= 0.
  (bitvector('n), int) -> bitvector('n)

$[complete]
function Align_bits (x, y) = $[overloaded { "name" = "Slice", "is_infix" = false }] Slice_int(Align_int(unsigned(x), y), 0, $[overloaded { "name" = "__size", "is_infix" = false }] bitvector_length(x))

overload Align = {Align_bits, Align_int}

infix 7 >>

infix 7 <<

overload operator << = {
  sail_shiftleft,
  _shl1,
  _shl8,
  _shl32,
  _shl_int,
  _shl_int_general
}

overload operator >> = {sail_shiftright, _shr32, _shr_int, _shr_int_general}

union exception = {
  Error_Undefined : unit,
  Error_See : string,
  Error_ImplementationDefined : string,
  Error_ReservedEncoding : unit,
  Error_ExceptionTaken : unit,
  Error_Unpredictable : unit,
  Error_ConstrainedUnpredictable : unit,
  Error_SError : bool
}

val ReservedEncoding : unit -> unit

$[complete]
function ReservedEncoding () = throw(Error_ReservedEncoding())

val DecStr = pure {_: "dec_str"}: int -> string

val append_str = pure {ocaml: "concat_str", interpreter: "concat_str", lem: "stringAppend", c: "concat_str", coq: "String.append", lean: "String.append"}: (string, string) -> string

val append_int : (string, int) -> string

$[complete]
function append_int (str : string, n : int) = {
    append_str(str, DecStr(n))
}

val append_bool : (string, bool) -> string

$[complete]
function append_bool (str : string, b : bool) = {
    append_str(str, if b then "true" else "false")
}

infixl 4 ++

overload operator ++ = {append_int, append_bool, append_str}

val print_newline : unit -> unit

$[complete]
function print_newline () = print_endline("")

overload println = {print_endline, print_newline}

val putchar = pure {ocaml: "putchar", lem: "putchar", interpreter: "putchar", c: "sail_putchar", coq: "putchar", lean: "putchar"}: int -> unit

val __UNKNOWN_bits : forall ('n : Int), 'n >= 0. int('n) -> bitvector('n)

$[complete]
function __UNKNOWN_bits n = undefined_bitvector($[overloaded { "name" = "__size", "is_infix" = false }] __id(n))

val __UNKNOWN_boolean : unit -> bool

$[complete]
function __UNKNOWN_boolean () : unit = undefined_bool()

type is_VL('vl: Int) -> Bool = 'vl in {128, 256, 512, 1024, 2048}

type vector_length = {('vl : Int), is_VL('vl). int('vl)}

register SEE : int

val EndOfInstruction : unit -> unit

$[complete]
function EndOfInstruction () = {
    throw(Error_ExceptionTaken())
}

val IsZeroBit : forall ('N : Int), 'N >= 0. bitvector('N) -> bitvector(1)

$[complete]
function IsZeroBit x = {
    return(if IsZero(x) then 0b1 else 0b0)
}

overload LSL = {sail_shiftleft}

overload LSR = {sail_shiftright}

overload ASR = {sail_arith_shiftright}

val ROR : forall ('N : Int) ('shift : Int), ('N > 0 & 'shift >= 0).
  (bitvector('N), int('shift)) -> bitvector('N)

$[complete]
function ROR (x, shift) = {
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_int(shift, 0) then
      x
    else
      let 'm =
        $[overloaded { "name" = "MOD", "is_infix" = false }] emod_nat(shift, $[overloaded { "name" = "__size", "is_infix" = false }] bitvector_length(x))
      in
        $[overloaded { "name" = "|", "is_infix" = true }] or_vec($[overloaded { "name" = "LSR", "is_infix" = false }] sail_shiftright(x, m), $[overloaded { "name" = "LSL", "is_infix" = false }] sail_shiftleft(x, $[overloaded { "name" = "-", "is_infix" = true }] sub_atom($[overloaded { "name" = "__size", "is_infix" = false }] bitvector_length(x), m)))
}

val Extend : forall ('M : Int) ('N : Int) ('is_unsigned : Bool), ('M >= 0 & 'N >= 0).
  (bitvector('M), int('N), bool('is_unsigned)) -> bitvector('N)

$[complete]
function Extend (x, N, is_unsigned) = {
    return(if is_unsigned then {
        assert(and_bool(gteq_int($[overloaded { "name" = "__size", "is_infix" = false }] bitvector_length(x), 0), gteq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(N), $[overloaded { "name" = "__size", "is_infix" = false }] bitvector_length(x))), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/builtins.sail:121.47-121.48");
        $[overloaded { "name" = "ZeroExtend", "is_infix" = false }] ZeroExtend0(x, N)
    } else {
        assert(and_bool(gt_int($[overloaded { "name" = "__size", "is_infix" = false }] bitvector_length(x), 0), gteq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(N), $[overloaded { "name" = "__size", "is_infix" = false }] bitvector_length(x))), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/builtins.sail:124.46-124.47");
        $[overloaded { "name" = "SignExtend", "is_infix" = false }] SignExtend0(x, N)
    })
}

val HighestSetBit : forall ('N : Int), 'N >= 0. bitvector('N) -> int

$[complete]
function HighestSetBit x = {
    foreach (i
    from $[overloaded { "name" = "-", "is_infix" = true }] sub_atom($[overloaded { "name" = "__size", "is_infix" = false }] bitvector_length(x), 1)
    to 0
    by 1
    in dec) {
        if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(x, i)], 0b1) then {
            return(i)
        };
        ()
    };
    return($[overloaded { "name" = "negate", "is_infix" = false }] negate_atom(1))
}

$[undefined_gen "skip"]
$[bitfield]
struct CPACR_EL1_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct CPTR_EL2_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct CPTR_EL3_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct EDSCR_Type = {bits : bitvector(32)}

$[undefined_gen "skip"]
$[bitfield]
struct GCSCRE0_EL1_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct GCSCR_EL1_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct GCSCR_EL2_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct GCSCR_EL3_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct GCSPR_EL0_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct GCSPR_EL1_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct GCSPR_EL2_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct GCSPR_EL3_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct GICC_CTLR_Type = {bits : bitvector(32)}

$[undefined_gen "skip"]
$[bitfield]
struct HCRX_EL2_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct HCR_EL2_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct HSCTLR_Type = {bits : bitvector(32)}

$[undefined_gen "skip"]
$[bitfield]
struct MAIRType = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct MDCCSR_EL0_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct MPAM0_EL1_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct MPAM1_EL1_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct MPAM2_EL2_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct MPAM3_EL3_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct MPAMHCR_EL2_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct MPAMIDR_EL1_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct MPAMSM_EL1_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct MPAMVPM0_EL2_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct MPAMVPM1_EL2_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct MPAMVPM2_EL2_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct MPAMVPM3_EL2_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct MPAMVPM4_EL2_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct MPAMVPM5_EL2_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct MPAMVPM6_EL2_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct MPAMVPM7_EL2_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct MPAMVPMV_EL2_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct S1PIRType = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct S2PIRType = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct SCRType = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct SCR_EL3_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct SCR_Type = {bits : bitvector(32)}

$[undefined_gen "skip"]
$[bitfield]
struct SCTLRType = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct SCTLR_EL1_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct SCTLR_EL2_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct SCTLR_EL3_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct SCTLR_Type = {bits : bitvector(32)}

$[undefined_gen "skip"]
$[bitfield]
struct SMCR_EL1_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct SMCR_EL2_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct SMCR_EL3_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct TCR_EL1_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct TCR_EL2_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct TCR_EL3_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct ZCR_EL1_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct ZCR_EL2_Type = {bits : bitvector(64)}

$[undefined_gen "skip"]
$[bitfield]
struct ZCR_EL3_Type = {bits : bitvector(64)}

$[fix_location]
val _get_HCR_EL2_Type_RW : HCR_EL2_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_HCR_EL2_Type_RW v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 31, 31)

$[fix_location]
val _get_SCR_EL3_Type_RW : SCR_EL3_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_SCR_EL3_Type_RW v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 10, 10)

overload _mod_RW = {_get_HCR_EL2_Type_RW}

overload _mod_RW = {_get_SCR_EL3_Type_RW}

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum Feature = {
  FEAT_AA32EL0,
  FEAT_AA32EL1,
  FEAT_AA32EL2,
  FEAT_AA32EL3,
  FEAT_AA64EL0,
  FEAT_AA64EL1,
  FEAT_AA64EL2,
  FEAT_AA64EL3,
  FEAT_EL0,
  FEAT_EL1,
  FEAT_EL2,
  FEAT_EL3,
  FEAT_AES,
  FEAT_AdvSIMD,
  FEAT_CSV2_1p1,
  FEAT_CSV2_1p2,
  FEAT_CSV2_2,
  FEAT_CSV2_3,
  FEAT_DoubleLock,
  FEAT_ETMv4,
  FEAT_ETMv4p1,
  FEAT_ETMv4p2,
  FEAT_ETMv4p3,
  FEAT_ETMv4p4,
  FEAT_ETMv4p5,
  FEAT_ETMv4p6,
  FEAT_ETS2,
  FEAT_FP,
  FEAT_GICv3,
  FEAT_GICv3_LEGACY,
  FEAT_GICv3_TDIR,
  FEAT_GICv3p1,
  FEAT_GICv4,
  FEAT_GICv4p1,
  FEAT_IVIPT,
  FEAT_PCSRv8,
  FEAT_PMULL,
  FEAT_PMUv3,
  FEAT_PMUv3_EXT,
  FEAT_PMUv3_EXT32,
  FEAT_SHA1,
  FEAT_SHA256,
  FEAT_TRC_EXT,
  FEAT_TRC_SR,
  FEAT_nTLBPA,
  FEAT_CRC32,
  FEAT_Debugv8p1,
  FEAT_HAFDBS,
  FEAT_HPDS,
  FEAT_LOR,
  FEAT_LSE,
  FEAT_PAN,
  FEAT_PMUv3p1,
  FEAT_RDM,
  FEAT_VHE,
  FEAT_VMID16,
  FEAT_AA32BF16,
  FEAT_AA32HPD,
  FEAT_AA32I8MM,
  FEAT_ASMv8p2,
  FEAT_DPB,
  FEAT_Debugv8p2,
  FEAT_EDHSR,
  FEAT_F32MM,
  FEAT_F64MM,
  FEAT_FP16,
  FEAT_HPDS2,
  FEAT_I8MM,
  FEAT_IESB,
  FEAT_LPA,
  FEAT_LSMAOC,
  FEAT_LVA,
  FEAT_MPAM,
  FEAT_PAN2,
  FEAT_PCSRv8p2,
  FEAT_RAS,
  FEAT_SHA3,
  FEAT_SHA512,
  FEAT_SM3,
  FEAT_SM4,
  FEAT_SPE,
  FEAT_SVE,
  FEAT_TTCNP,
  FEAT_UAO,
  FEAT_VPIPT,
  FEAT_XNX,
  FEAT_CCIDX,
  FEAT_CONSTPACFIELD,
  FEAT_EPAC,
  FEAT_FCMA,
  FEAT_FPAC,
  FEAT_FPACCOMBINE,
  FEAT_JSCVT,
  FEAT_LRCPC,
  FEAT_NV,
  FEAT_PACIMP,
  FEAT_PACQARMA3,
  FEAT_PACQARMA5,
  FEAT_PAuth,
  FEAT_SPEv1p1,
  FEAT_AMUv1,
  FEAT_BBM,
  FEAT_CNTSC,
  FEAT_DIT,
  FEAT_Debugv8p4,
  FEAT_DotProd,
  FEAT_DoubleFault,
  FEAT_FHM,
  FEAT_FlagM,
  FEAT_IDST,
  FEAT_LRCPC2,
  FEAT_LSE2,
  FEAT_NV2,
  FEAT_PMUv3p4,
  FEAT_RASSAv1p1,
  FEAT_RASv1p1,
  FEAT_S2FWB,
  FEAT_SEL2,
  FEAT_TLBIOS,
  FEAT_TLBIRANGE,
  FEAT_TRF,
  FEAT_TTL,
  FEAT_TTST,
  FEAT_BTI,
  FEAT_CSV2,
  FEAT_CSV3,
  FEAT_DPB2,
  FEAT_E0PD,
  FEAT_EVT,
  FEAT_ExS,
  FEAT_FRINTTS,
  FEAT_FlagM2,
  FEAT_GTG,
  FEAT_MTE,
  FEAT_MTE2,
  FEAT_PMUv3p5,
  FEAT_RNG,
  FEAT_RNG_TRAP,
  FEAT_SB,
  FEAT_SPECRES,
  FEAT_SSBS,
  FEAT_SSBS2,
  FEAT_AMUv1p1,
  FEAT_BF16,
  FEAT_DGH,
  FEAT_ECV,
  FEAT_FGT,
  FEAT_HPMN0,
  FEAT_MPAMv0p1,
  FEAT_MPAMv1p1,
  FEAT_MTPMU,
  FEAT_PAuth2,
  FEAT_TWED,
  FEAT_AFP,
  FEAT_EBF16,
  FEAT_HCX,
  FEAT_LPA2,
  FEAT_LS64,
  FEAT_LS64_ACCDATA,
  FEAT_LS64_V,
  FEAT_MTE3,
  FEAT_PAN3,
  FEAT_PMUv3p7,
  FEAT_RPRES,
  FEAT_SPEv1p2,
  FEAT_WFxT,
  FEAT_XS,
  FEAT_CMOW,
  FEAT_Debugv8p8,
  FEAT_GICv3_NMI,
  FEAT_HBC,
  FEAT_MOPS,
  FEAT_NMI,
  FEAT_PMUv3_EXT64,
  FEAT_PMUv3_TH,
  FEAT_PMUv3p8,
  FEAT_SCTLR2,
  FEAT_SPEv1p3,
  FEAT_TCR2,
  FEAT_TIDCP1,
  FEAT_ADERR,
  FEAT_AIE,
  FEAT_ANERR,
  FEAT_CLRBHB,
  FEAT_CSSC,
  FEAT_Debugv8p9,
  FEAT_DoubleFault2,
  FEAT_ECBHB,
  FEAT_FGT2,
  FEAT_HAFT,
  FEAT_LRCPC3,
  FEAT_MTE4,
  FEAT_MTE_ASYM_FAULT,
  FEAT_MTE_ASYNC,
  FEAT_MTE_CANONICAL_TAGS,
  FEAT_MTE_NO_ADDRESS_TAGS,
  FEAT_MTE_PERM,
  FEAT_MTE_STORE_ONLY,
  FEAT_MTE_TAGGED_FAR,
  FEAT_PCSRv8p9,
  FEAT_PFAR,
  FEAT_PMUv3_EDGE,
  FEAT_PMUv3_ICNTR,
  FEAT_PMUv3_SS,
  FEAT_PMUv3p9,
  FEAT_PRFMSLC,
  FEAT_RASSAv2,
  FEAT_RASv2,
  FEAT_RPRFM,
  FEAT_S1PIE,
  FEAT_S1POE,
  FEAT_S2PIE,
  FEAT_S2POE,
  FEAT_SPECRES2,
  FEAT_SPE_CRR,
  FEAT_SPE_FDS,
  FEAT_SPEv1p4,
  FEAT_SPMU,
  FEAT_THE,
  FEAT_DoPD,
  FEAT_ETE,
  FEAT_SVE2,
  FEAT_SVE_AES,
  FEAT_SVE_BitPerm,
  FEAT_SVE_PMULL128,
  FEAT_SVE_SHA3,
  FEAT_SVE_SM4,
  FEAT_TME,
  FEAT_TRBE,
  FEAT_ETEv1p1,
  FEAT_BRBE,
  FEAT_ETEv1p2,
  FEAT_RME,
  FEAT_SME,
  FEAT_SME_F64F64,
  FEAT_SME_FA64,
  FEAT_SME_I16I64,
  FEAT_BRBEv1p1,
  FEAT_MEC,
  FEAT_SME2,
  FEAT_ABLE,
  FEAT_CHK,
  FEAT_D128,
  FEAT_EBEP,
  FEAT_ETEv1p3,
  FEAT_GCS,
  FEAT_ITE,
  FEAT_LSE128,
  FEAT_LVA3,
  FEAT_SEBEP,
  FEAT_SME2p1,
  FEAT_SME_F16F16,
  FEAT_SVE2p1,
  FEAT_SVE_B16B16,
  FEAT_SYSINSTR128,
  FEAT_SYSREG128,
  FEAT_TRBE_EXT,
  FEAT_TRBE_MPAM
}

val num_of_Feature : Feature -> {('e : Int), (0 <= 'e & 'e <= 257). int('e)}

$[complete]
function num_of_Feature arg# = $[complete] match arg# {
  FEAT_AA32EL0 => 0,
  FEAT_AA32EL1 => 1,
  FEAT_AA32EL2 => 2,
  FEAT_AA32EL3 => 3,
  FEAT_AA64EL0 => 4,
  FEAT_AA64EL1 => 5,
  FEAT_AA64EL2 => 6,
  FEAT_AA64EL3 => 7,
  FEAT_EL0 => 8,
  FEAT_EL1 => 9,
  FEAT_EL2 => 10,
  FEAT_EL3 => 11,
  FEAT_AES => 12,
  FEAT_AdvSIMD => 13,
  FEAT_CSV2_1p1 => 14,
  FEAT_CSV2_1p2 => 15,
  FEAT_CSV2_2 => 16,
  FEAT_CSV2_3 => 17,
  FEAT_DoubleLock => 18,
  FEAT_ETMv4 => 19,
  FEAT_ETMv4p1 => 20,
  FEAT_ETMv4p2 => 21,
  FEAT_ETMv4p3 => 22,
  FEAT_ETMv4p4 => 23,
  FEAT_ETMv4p5 => 24,
  FEAT_ETMv4p6 => 25,
  FEAT_ETS2 => 26,
  FEAT_FP => 27,
  FEAT_GICv3 => 28,
  FEAT_GICv3_LEGACY => 29,
  FEAT_GICv3_TDIR => 30,
  FEAT_GICv3p1 => 31,
  FEAT_GICv4 => 32,
  FEAT_GICv4p1 => 33,
  FEAT_IVIPT => 34,
  FEAT_PCSRv8 => 35,
  FEAT_PMULL => 36,
  FEAT_PMUv3 => 37,
  FEAT_PMUv3_EXT => 38,
  FEAT_PMUv3_EXT32 => 39,
  FEAT_SHA1 => 40,
  FEAT_SHA256 => 41,
  FEAT_TRC_EXT => 42,
  FEAT_TRC_SR => 43,
  FEAT_nTLBPA => 44,
  FEAT_CRC32 => 45,
  FEAT_Debugv8p1 => 46,
  FEAT_HAFDBS => 47,
  FEAT_HPDS => 48,
  FEAT_LOR => 49,
  FEAT_LSE => 50,
  FEAT_PAN => 51,
  FEAT_PMUv3p1 => 52,
  FEAT_RDM => 53,
  FEAT_VHE => 54,
  FEAT_VMID16 => 55,
  FEAT_AA32BF16 => 56,
  FEAT_AA32HPD => 57,
  FEAT_AA32I8MM => 58,
  FEAT_ASMv8p2 => 59,
  FEAT_DPB => 60,
  FEAT_Debugv8p2 => 61,
  FEAT_EDHSR => 62,
  FEAT_F32MM => 63,
  FEAT_F64MM => 64,
  FEAT_FP16 => 65,
  FEAT_HPDS2 => 66,
  FEAT_I8MM => 67,
  FEAT_IESB => 68,
  FEAT_LPA => 69,
  FEAT_LSMAOC => 70,
  FEAT_LVA => 71,
  FEAT_MPAM => 72,
  FEAT_PAN2 => 73,
  FEAT_PCSRv8p2 => 74,
  FEAT_RAS => 75,
  FEAT_SHA3 => 76,
  FEAT_SHA512 => 77,
  FEAT_SM3 => 78,
  FEAT_SM4 => 79,
  FEAT_SPE => 80,
  FEAT_SVE => 81,
  FEAT_TTCNP => 82,
  FEAT_UAO => 83,
  FEAT_VPIPT => 84,
  FEAT_XNX => 85,
  FEAT_CCIDX => 86,
  FEAT_CONSTPACFIELD => 87,
  FEAT_EPAC => 88,
  FEAT_FCMA => 89,
  FEAT_FPAC => 90,
  FEAT_FPACCOMBINE => 91,
  FEAT_JSCVT => 92,
  FEAT_LRCPC => 93,
  FEAT_NV => 94,
  FEAT_PACIMP => 95,
  FEAT_PACQARMA3 => 96,
  FEAT_PACQARMA5 => 97,
  FEAT_PAuth => 98,
  FEAT_SPEv1p1 => 99,
  FEAT_AMUv1 => 100,
  FEAT_BBM => 101,
  FEAT_CNTSC => 102,
  FEAT_DIT => 103,
  FEAT_Debugv8p4 => 104,
  FEAT_DotProd => 105,
  FEAT_DoubleFault => 106,
  FEAT_FHM => 107,
  FEAT_FlagM => 108,
  FEAT_IDST => 109,
  FEAT_LRCPC2 => 110,
  FEAT_LSE2 => 111,
  FEAT_NV2 => 112,
  FEAT_PMUv3p4 => 113,
  FEAT_RASSAv1p1 => 114,
  FEAT_RASv1p1 => 115,
  FEAT_S2FWB => 116,
  FEAT_SEL2 => 117,
  FEAT_TLBIOS => 118,
  FEAT_TLBIRANGE => 119,
  FEAT_TRF => 120,
  FEAT_TTL => 121,
  FEAT_TTST => 122,
  FEAT_BTI => 123,
  FEAT_CSV2 => 124,
  FEAT_CSV3 => 125,
  FEAT_DPB2 => 126,
  FEAT_E0PD => 127,
  FEAT_EVT => 128,
  FEAT_ExS => 129,
  FEAT_FRINTTS => 130,
  FEAT_FlagM2 => 131,
  FEAT_GTG => 132,
  FEAT_MTE => 133,
  FEAT_MTE2 => 134,
  FEAT_PMUv3p5 => 135,
  FEAT_RNG => 136,
  FEAT_RNG_TRAP => 137,
  FEAT_SB => 138,
  FEAT_SPECRES => 139,
  FEAT_SSBS => 140,
  FEAT_SSBS2 => 141,
  FEAT_AMUv1p1 => 142,
  FEAT_BF16 => 143,
  FEAT_DGH => 144,
  FEAT_ECV => 145,
  FEAT_FGT => 146,
  FEAT_HPMN0 => 147,
  FEAT_MPAMv0p1 => 148,
  FEAT_MPAMv1p1 => 149,
  FEAT_MTPMU => 150,
  FEAT_PAuth2 => 151,
  FEAT_TWED => 152,
  FEAT_AFP => 153,
  FEAT_EBF16 => 154,
  FEAT_HCX => 155,
  FEAT_LPA2 => 156,
  FEAT_LS64 => 157,
  FEAT_LS64_ACCDATA => 158,
  FEAT_LS64_V => 159,
  FEAT_MTE3 => 160,
  FEAT_PAN3 => 161,
  FEAT_PMUv3p7 => 162,
  FEAT_RPRES => 163,
  FEAT_SPEv1p2 => 164,
  FEAT_WFxT => 165,
  FEAT_XS => 166,
  FEAT_CMOW => 167,
  FEAT_Debugv8p8 => 168,
  FEAT_GICv3_NMI => 169,
  FEAT_HBC => 170,
  FEAT_MOPS => 171,
  FEAT_NMI => 172,
  FEAT_PMUv3_EXT64 => 173,
  FEAT_PMUv3_TH => 174,
  FEAT_PMUv3p8 => 175,
  FEAT_SCTLR2 => 176,
  FEAT_SPEv1p3 => 177,
  FEAT_TCR2 => 178,
  FEAT_TIDCP1 => 179,
  FEAT_ADERR => 180,
  FEAT_AIE => 181,
  FEAT_ANERR => 182,
  FEAT_CLRBHB => 183,
  FEAT_CSSC => 184,
  FEAT_Debugv8p9 => 185,
  FEAT_DoubleFault2 => 186,
  FEAT_ECBHB => 187,
  FEAT_FGT2 => 188,
  FEAT_HAFT => 189,
  FEAT_LRCPC3 => 190,
  FEAT_MTE4 => 191,
  FEAT_MTE_ASYM_FAULT => 192,
  FEAT_MTE_ASYNC => 193,
  FEAT_MTE_CANONICAL_TAGS => 194,
  FEAT_MTE_NO_ADDRESS_TAGS => 195,
  FEAT_MTE_PERM => 196,
  FEAT_MTE_STORE_ONLY => 197,
  FEAT_MTE_TAGGED_FAR => 198,
  FEAT_PCSRv8p9 => 199,
  FEAT_PFAR => 200,
  FEAT_PMUv3_EDGE => 201,
  FEAT_PMUv3_ICNTR => 202,
  FEAT_PMUv3_SS => 203,
  FEAT_PMUv3p9 => 204,
  FEAT_PRFMSLC => 205,
  FEAT_RASSAv2 => 206,
  FEAT_RASv2 => 207,
  FEAT_RPRFM => 208,
  FEAT_S1PIE => 209,
  FEAT_S1POE => 210,
  FEAT_S2PIE => 211,
  FEAT_S2POE => 212,
  FEAT_SPECRES2 => 213,
  FEAT_SPE_CRR => 214,
  FEAT_SPE_FDS => 215,
  FEAT_SPEv1p4 => 216,
  FEAT_SPMU => 217,
  FEAT_THE => 218,
  FEAT_DoPD => 219,
  FEAT_ETE => 220,
  FEAT_SVE2 => 221,
  FEAT_SVE_AES => 222,
  FEAT_SVE_BitPerm => 223,
  FEAT_SVE_PMULL128 => 224,
  FEAT_SVE_SHA3 => 225,
  FEAT_SVE_SM4 => 226,
  FEAT_TME => 227,
  FEAT_TRBE => 228,
  FEAT_ETEv1p1 => 229,
  FEAT_BRBE => 230,
  FEAT_ETEv1p2 => 231,
  FEAT_RME => 232,
  FEAT_SME => 233,
  FEAT_SME_F64F64 => 234,
  FEAT_SME_FA64 => 235,
  FEAT_SME_I16I64 => 236,
  FEAT_BRBEv1p1 => 237,
  FEAT_MEC => 238,
  FEAT_SME2 => 239,
  FEAT_ABLE => 240,
  FEAT_CHK => 241,
  FEAT_D128 => 242,
  FEAT_EBEP => 243,
  FEAT_ETEv1p3 => 244,
  FEAT_GCS => 245,
  FEAT_ITE => 246,
  FEAT_LSE128 => 247,
  FEAT_LVA3 => 248,
  FEAT_SEBEP => 249,
  FEAT_SME2p1 => 250,
  FEAT_SME_F16F16 => 251,
  FEAT_SVE2p1 => 252,
  FEAT_SVE_B16B16 => 253,
  FEAT_SYSINSTR128 => 254,
  FEAT_SYSREG128 => 255,
  FEAT_TRBE_EXT => 256,
  FEAT_TRBE_MPAM => 257
}

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum ArchVersion = {
  v8Ap0,
  v8Ap1,
  v8Ap2,
  v8Ap3,
  v8Ap4,
  v8Ap5,
  v8Ap6,
  v8Ap7,
  v8Ap8,
  v8Ap9,
  v9Ap0,
  v9Ap1,
  v9Ap2,
  v9Ap3,
  v9Ap4
}

register FEAT_AES_IMPLEMENTED : bool = true

register FEAT_PMULL_IMPLEMENTED : bool = true

register FEAT_SHA1_IMPLEMENTED : bool = true

register FEAT_SHA256_IMPLEMENTED : bool = true

register FEAT_VMID16_IMPLEMENTED : bool = true

register FEAT_AA32HPD_IMPLEMENTED : bool = true

register FEAT_FP16_IMPLEMENTED : bool = true

register FEAT_MPAM_IMPLEMENTED : bool = true

register FEAT_SHA3_IMPLEMENTED : bool = true

register FEAT_SHA512_IMPLEMENTED : bool = true

register FEAT_SM3_IMPLEMENTED : bool = true

register FEAT_SM4_IMPLEMENTED : bool = true

register FEAT_CONSTPACFIELD_IMPLEMENTED : bool = false

register FEAT_EPAC_IMPLEMENTED : bool = false

register FEAT_NV_IMPLEMENTED : bool = true

register FEAT_PACIMP_IMPLEMENTED : bool = false

register FEAT_PACQARMA3_IMPLEMENTED : bool = false

register FEAT_PACQARMA5_IMPLEMENTED : bool = true

register FEAT_CNTSC_IMPLEMENTED : bool = true

register FEAT_NV2_IMPLEMENTED : bool = true

register FEAT_RNG_IMPLEMENTED : bool = true

register FEAT_LPA2_IMPLEMENTED : bool = true

register FEAT_LS64_IMPLEMENTED : bool = true

register FEAT_LS64_ACCDATA_IMPLEMENTED : bool = true

register FEAT_LS64_V_IMPLEMENTED : bool = true

register FEAT_MTE3_IMPLEMENTED : bool = true

register FEAT_PAN3_IMPLEMENTED : bool = true

register FEAT_WFxT_IMPLEMENTED : bool = true

register FEAT_PMUv3_TH_IMPLEMENTED : bool = true

register FEAT_SCTLR2_IMPLEMENTED : bool = true

register FEAT_TCR2_IMPLEMENTED : bool = true

register FEAT_CLRBHB_IMPLEMENTED : bool = true

register FEAT_MTE4_IMPLEMENTED : bool = true

register FEAT_MTE_CANONICAL_TAGS_IMPLEMENTED : bool = true

register FEAT_MTE_PERM_IMPLEMENTED : bool = true

register FEAT_MTE_STORE_ONLY_IMPLEMENTED : bool = true

register FEAT_S1PIE_IMPLEMENTED : bool = true

register FEAT_S1POE_IMPLEMENTED : bool = true

register FEAT_S2PIE_IMPLEMENTED : bool = true

register FEAT_S2POE_IMPLEMENTED : bool = true

register FEAT_THE_IMPLEMENTED : bool = true

register FEAT_BRBE_IMPLEMENTED : bool = true

register FEAT_RME_IMPLEMENTED : bool = true

register FEAT_SME_IMPLEMENTED : bool = true

register FEAT_SME_FA64_IMPLEMENTED : bool = true

register FEAT_BRBEv1p1_IMPLEMENTED : bool = true

register FEAT_D128_IMPLEMENTED : bool = true

register FEAT_LSE128_IMPLEMENTED : bool = true

register FEAT_LVA3_IMPLEMENTED : bool = true

register FEAT_SYSINSTR128_IMPLEMENTED : bool = true

register FEAT_SYSREG128_IMPLEMENTED : bool = true

register FeatureImpl : vector(259, bool)

val IsFeatureImplemented : Feature -> bool

$[complete]
function IsFeatureImplemented feat = {
    return($[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] plain_vector_access(FeatureImpl, num_of_Feature(feat)))
}

val Mk_SCRType : bitvector(64) -> SCRType

$[complete]
function Mk_SCRType v = struct SCRType { bits = v }

$[fix_location]
val _get_SCRType_NS : SCRType -> bitvector(1)

$[complete]
$[fix_location]
function _get_SCRType_NS v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 0, 0)

$[fix_location]
val _get_SCR_EL3_Type_NS : SCR_EL3_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_SCR_EL3_Type_NS v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 0, 0)

$[fix_location]
val _get_SCR_Type_NS : SCR_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_SCR_Type_NS v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 0, 0)

overload _mod_NS = {_get_SCRType_NS}

overload _mod_NS = {_get_SCR_EL3_Type_NS}

overload _mod_NS = {_get_SCR_Type_NS}

val Mk_SCTLRType : bitvector(64) -> SCTLRType

$[complete]
function Mk_SCTLRType v = struct SCTLRType { bits = v }

$[fix_location]
val _get_HSCTLR_Type_A : HSCTLR_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_HSCTLR_Type_A v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 1, 1)

$[fix_location]
val _get_SCTLR_EL1_Type_A : SCTLR_EL1_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_SCTLR_EL1_Type_A v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 1, 1)

$[fix_location]
val _get_SCTLR_EL2_Type_A : SCTLR_EL2_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_SCTLR_EL2_Type_A v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 1, 1)

$[fix_location]
val _get_SCTLR_EL3_Type_A : SCTLR_EL3_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_SCTLR_EL3_Type_A v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 1, 1)

$[fix_location]
val _get_SCTLR_Type_A : SCTLR_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_SCTLR_Type_A v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 1, 1)

overload _mod_A = {_get_HSCTLR_Type_A}

overload _mod_A = {_get_SCTLR_EL2_Type_A}

overload _mod_A = {_get_SCTLR_EL1_Type_A}

overload _mod_A = {_get_SCTLR_EL3_Type_A}

overload _mod_A = {_get_SCTLR_Type_A}

$[fix_location]
val _get_SCTLRType_E0E : SCTLRType -> bitvector(1)

$[complete]
$[fix_location]
function _get_SCTLRType_E0E v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 24, 24)

overload _mod_E0E = {_get_SCTLRType_E0E}

$[fix_location]
val _get_SCTLRType_EE : SCTLRType -> bitvector(1)

$[complete]
$[fix_location]
function _get_SCTLRType_EE v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 25, 25)

$[fix_location]
val _get_SCTLR_EL2_Type_EE : SCTLR_EL2_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_SCTLR_EL2_Type_EE v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 25, 25)

overload _mod_EE = {_get_SCTLRType_EE}

overload _mod_EE = {_get_SCTLR_EL2_Type_EE}

$[fix_location]
val _get_SCTLRType_SA : SCTLRType -> bitvector(1)

$[complete]
$[fix_location]
function _get_SCTLRType_SA v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 3, 3)

overload _mod_SA = {_get_SCTLRType_SA}

$[fix_location]
val _get_SCTLRType_SA0 : SCTLRType -> bitvector(1)

$[complete]
$[fix_location]
function _get_SCTLRType_SA0 v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 4, 4)

overload _mod_SA0 = {_get_SCTLRType_SA0}

$[fix_location]
val _get_SCTLRType_nAA : SCTLRType -> bitvector(1)

$[complete]
$[fix_location]
function _get_SCTLRType_nAA v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 6, 6)

overload _mod_nAA = {_get_SCTLRType_nAA}

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum SecurityState = {SS_NonSecure, SS_Root, SS_Realm, SS_Secure}

val undefined_SecurityState : unit -> SecurityState

$[complete]
function undefined_SecurityState () = internal_pick([|SS_NonSecure, SS_Root, SS_Realm, SS_Secure|])

let M32_User : bits(5) = 0b10000

let M32_FIQ : bits(5) = 0b10001

let M32_IRQ : bits(5) = 0b10010

let M32_Svc : bits(5) = 0b10011

let M32_Monitor : bits(5) = 0b10110

let M32_Abort : bits(5) = 0b10111

let M32_Hyp : bits(5) = 0b11010

let M32_Undef : bits(5) = 0b11011

let M32_System : bits(5) = 0b11111

let EL3 : bits(2) = 0b11

let EL2 : bits(2) = 0b10

let EL1 : bits(2) = 0b01

let EL0 : bits(2) = 0b00

$[undefined_gen "skip"]
struct ProcState = {
  N : bits(1),
  Z : bits(1),
  C : bits(1),
  V : bits(1),
  D : bits(1),
  A : bits(1),
  I : bits(1),
  F : bits(1),
  EXLOCK : bits(1),
  PAN : bits(1),
  UAO : bits(1),
  DIT : bits(1),
  TCO : bits(1),
  PM : bits(1),
  PPEND : bits(1),
  BTYPE : bits(2),
  ZA : bits(1),
  SM : bits(1),
  ALLINT : bits(1),
  SS : bits(1),
  IL : bits(1),
  EL : bits(2),
  nRW : bits(1),
  SP : bits(1),
  Q : bits(1),
  GE : bits(4),
  SSBS : bits(1),
  IT : bits(8),
  J : bits(1),
  T : bits(1),
  E : bits(1),
  M : bits(5)
}

val undefined_ProcState : unit -> ProcState

$[complete]
function undefined_ProcState () = struct ProcState { N = undefined_bitvector(1), Z = undefined_bitvector(1), C = undefined_bitvector(1), V = undefined_bitvector(1), D = undefined_bitvector(1), A = undefined_bitvector(1), I = undefined_bitvector(1), F = undefined_bitvector(1), EXLOCK = undefined_bitvector(1), PAN = undefined_bitvector(1), UAO = undefined_bitvector(1), DIT = undefined_bitvector(1), TCO = undefined_bitvector(1), PM = undefined_bitvector(1), PPEND = undefined_bitvector(1), BTYPE = undefined_bitvector(2), ZA = undefined_bitvector(1), SM = undefined_bitvector(1), ALLINT = undefined_bitvector(1), SS = undefined_bitvector(1), IL = undefined_bitvector(1), EL = undefined_bitvector(2), nRW = undefined_bitvector(1), SP = undefined_bitvector(1), Q = undefined_bitvector(1), GE = undefined_bitvector(4), SSBS = undefined_bitvector(1), IT = undefined_bitvector(8), J = undefined_bitvector(1), T = undefined_bitvector(1), E = undefined_bitvector(1), M = undefined_bitvector(5) }

register PSTATE : ProcState

type PARTIDtype = bits(16)

val __UNKNOWN_PARTIDtype : unit -> bitvector(16)

$[complete]
function __UNKNOWN_PARTIDtype () = undefined_bitvector(16)

type PMGtype = bits(8)

val __UNKNOWN_PMGtype : unit -> bitvector(8)

$[complete]
function __UNKNOWN_PMGtype () = undefined_bitvector(8)

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum PARTIDspaceType = {
  PIdSpace_Secure,
  PIdSpace_Root,
  PIdSpace_Realm,
  PIdSpace_NonSecure
}

val undefined_PARTIDspaceType : unit -> PARTIDspaceType

$[complete]
function undefined_PARTIDspaceType () = internal_pick([|PIdSpace_Secure, PIdSpace_Root, PIdSpace_Realm, PIdSpace_NonSecure|])

$[undefined_gen "skip"]
struct MPAMinfo = {
  mpam_sp : PARTIDspaceType,
  partid : PARTIDtype,
  pmg : PMGtype
}

val undefined_MPAMinfo : unit -> MPAMinfo

$[complete]
function undefined_MPAMinfo () = struct MPAMinfo { mpam_sp = undefined_PARTIDspaceType(), partid = undefined_bitvector(16), pmg = undefined_bitvector(8) }

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum AccessType = {
  AccessType_IFETCH,
  AccessType_GPR,
  AccessType_ASIMD,
  AccessType_SVE,
  AccessType_SME,
  AccessType_IC,
  AccessType_DC,
  AccessType_DCZero,
  AccessType_AT,
  AccessType_NV2,
  AccessType_SPE,
  AccessType_GCS,
  AccessType_GPTW,
  AccessType_TTW
}

val undefined_AccessType : unit -> AccessType

$[complete]
function undefined_AccessType () = internal_pick([|AccessType_IFETCH, AccessType_GPR, AccessType_ASIMD, AccessType_SVE, AccessType_SME, AccessType_IC, AccessType_DC, AccessType_DCZero, AccessType_AT, AccessType_NV2, AccessType_SPE, AccessType_GCS, AccessType_GPTW, AccessType_TTW|])

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum MemOp = {MemOp_LOAD, MemOp_STORE, MemOp_PREFETCH}

val undefined_MemOp : unit -> MemOp

$[complete]
function undefined_MemOp () = internal_pick([|MemOp_LOAD, MemOp_STORE, MemOp_PREFETCH|])

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum VARange = {VARange_LOWER, VARange_UPPER}

val undefined_VARange : unit -> VARange

$[complete]
function undefined_VARange () = internal_pick([|VARange_LOWER, VARange_UPPER|])

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum MemAtomicOp = {
  MemAtomicOp_GCSSS1,
  MemAtomicOp_ADD,
  MemAtomicOp_BIC,
  MemAtomicOp_EOR,
  MemAtomicOp_ORR,
  MemAtomicOp_SMAX,
  MemAtomicOp_SMIN,
  MemAtomicOp_UMAX,
  MemAtomicOp_UMIN,
  MemAtomicOp_SWP,
  MemAtomicOp_CAS
}

val undefined_MemAtomicOp : unit -> MemAtomicOp

$[complete]
function undefined_MemAtomicOp () = internal_pick([|MemAtomicOp_GCSSS1, MemAtomicOp_ADD, MemAtomicOp_BIC, MemAtomicOp_EOR, MemAtomicOp_ORR, MemAtomicOp_SMAX, MemAtomicOp_SMIN, MemAtomicOp_UMAX, MemAtomicOp_UMIN, MemAtomicOp_SWP, MemAtomicOp_CAS|])

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum CacheOp = {CacheOp_Clean, CacheOp_Invalidate, CacheOp_CleanInvalidate}

val undefined_CacheOp : unit -> CacheOp

$[complete]
function undefined_CacheOp () = internal_pick([|CacheOp_Clean, CacheOp_Invalidate, CacheOp_CleanInvalidate|])

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum CacheOpScope = {
  CacheOpScope_SetWay,
  CacheOpScope_PoU,
  CacheOpScope_PoC,
  CacheOpScope_PoE,
  CacheOpScope_PoP,
  CacheOpScope_PoDP,
  CacheOpScope_PoPA,
  CacheOpScope_ALLU,
  CacheOpScope_ALLUIS
}

val undefined_CacheOpScope : unit -> CacheOpScope

$[complete]
function undefined_CacheOpScope () = internal_pick([|CacheOpScope_SetWay, CacheOpScope_PoU, CacheOpScope_PoC, CacheOpScope_PoE, CacheOpScope_PoP, CacheOpScope_PoDP, CacheOpScope_PoPA, CacheOpScope_ALLU, CacheOpScope_ALLUIS|])

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum CacheType = {
  CacheType_Data,
  CacheType_Tag,
  CacheType_Data_Tag,
  CacheType_Instruction
}

val undefined_CacheType : unit -> CacheType

$[complete]
function undefined_CacheType () = internal_pick([|CacheType_Data, CacheType_Tag, CacheType_Data_Tag, CacheType_Instruction|])

$[undefined_gen "skip"]
struct AccessDescriptor = {
  acctype : AccessType,
  el : bits(2),
  ss : SecurityState,
  acqsc : bool,
  acqpc : bool,
  relsc : bool,
  limitedordered : bool,
  exclusive : bool,
  atomicop : bool,
  modop : MemAtomicOp,
  nontemporal : bool,
  read : bool,
  write : bool,
  cacheop : CacheOp,
  opscope : CacheOpScope,
  cachetype : CacheType,
  pan : bool,
  transactional : bool,
  nonfault : bool,
  firstfault : bool,
  first : bool,
  contiguous : bool,
  streamingsve : bool,
  ls64 : bool,
  mops : bool,
  rcw : bool,
  rcws : bool,
  toplevel : bool,
  varange : VARange,
  a32lsmd : bool,
  tagchecked : bool,
  tagaccess : bool,
  mpam : MPAMinfo
}

val undefined_AccessDescriptor : unit -> AccessDescriptor

$[complete]
function undefined_AccessDescriptor () = struct AccessDescriptor { acctype = undefined_AccessType(), el = undefined_bitvector(2), ss = undefined_SecurityState(), acqsc = undefined_bool(), acqpc = undefined_bool(), relsc = undefined_bool(), limitedordered = undefined_bool(), exclusive = undefined_bool(), atomicop = undefined_bool(), modop = undefined_MemAtomicOp(), nontemporal = undefined_bool(), read = undefined_bool(), write = undefined_bool(), cacheop = undefined_CacheOp(), opscope = undefined_CacheOpScope(), cachetype = undefined_CacheType(), pan = undefined_bool(), transactional = undefined_bool(), nonfault = undefined_bool(), firstfault = undefined_bool(), first = undefined_bool(), contiguous = undefined_bool(), streamingsve = undefined_bool(), ls64 = undefined_bool(), mops = undefined_bool(), rcw = undefined_bool(), rcws = undefined_bool(), toplevel = undefined_bool(), varange = undefined_VARange(), a32lsmd = undefined_bool(), tagchecked = undefined_bool(), tagaccess = undefined_bool(), mpam = undefined_MPAMinfo() }

val __UNKNOWN_AccessDescriptor : unit -> AccessDescriptor

$[complete]
function __UNKNOWN_AccessDescriptor () = undefined_AccessDescriptor()

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum MemType = {MemType_Normal, MemType_Device}

val undefined_MemType : unit -> MemType

$[complete]
function undefined_MemType () = internal_pick([|MemType_Normal, MemType_Device|])

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum DeviceType = {
  DeviceType_GRE,
  DeviceType_nGRE,
  DeviceType_nGnRE,
  DeviceType_nGnRnE
}

val undefined_DeviceType : unit -> DeviceType

$[complete]
function undefined_DeviceType () = internal_pick([|DeviceType_GRE, DeviceType_nGRE, DeviceType_nGnRE, DeviceType_nGnRnE|])

$[undefined_gen "skip"]
struct MemAttrHints = {attrs : bits(2), hints : bits(2), transient : bool}

val undefined_MemAttrHints : unit -> MemAttrHints

$[complete]
function undefined_MemAttrHints () = struct MemAttrHints { attrs = undefined_bitvector(2), hints = undefined_bitvector(2), transient = undefined_bool() }

let MemAttr_WB : bits(2) = 0b11

let MemHint_RWA : bits(2) = 0b11

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum Shareability = {Shareability_NSH, Shareability_ISH, Shareability_OSH}

val undefined_Shareability : unit -> Shareability

$[complete]
function undefined_Shareability () = internal_pick([|Shareability_NSH, Shareability_ISH, Shareability_OSH|])

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum MemTagType = {
  MemTag_Untagged,
  MemTag_AllocationTagged,
  MemTag_CanonicallyTagged
}

val undefined_MemTagType : unit -> MemTagType

$[complete]
function undefined_MemTagType () = internal_pick([|MemTag_Untagged, MemTag_AllocationTagged, MemTag_CanonicallyTagged|])

$[undefined_gen "skip"]
struct MemoryAttributes = {
  memtype : MemType,
  device : DeviceType,
  inner : MemAttrHints,
  outer : MemAttrHints,
  shareability : Shareability,
  tags : MemTagType,
  notagaccess : bool,
  xs : bits(1)
}

val undefined_MemoryAttributes : unit -> MemoryAttributes

$[complete]
function undefined_MemoryAttributes () = struct MemoryAttributes { memtype = undefined_MemType(), device = undefined_DeviceType(), inner = undefined_MemAttrHints(), outer = undefined_MemAttrHints(), shareability = undefined_Shareability(), tags = undefined_MemTagType(), notagaccess = undefined_bool(), xs = undefined_bitvector(1) }

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum PASpace = {PAS_NonSecure, PAS_Secure, PAS_Root, PAS_Realm}

val undefined_PASpace : unit -> PASpace

$[complete]
function undefined_PASpace () = internal_pick([|PAS_NonSecure, PAS_Secure, PAS_Root, PAS_Realm|])

$[undefined_gen "skip"]
struct FullAddress = {paspace : PASpace, address : bits(56)}

val undefined_FullAddress : unit -> FullAddress

$[complete]
function undefined_FullAddress () = struct FullAddress { paspace = undefined_PASpace(), address = undefined_bitvector(56) }

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum GPCF = {GPCF_None, GPCF_AddressSize, GPCF_Walk, GPCF_EABT, GPCF_Fail}

val undefined_GPCF : unit -> GPCF

$[complete]
function undefined_GPCF () = internal_pick([|GPCF_None, GPCF_AddressSize, GPCF_Walk, GPCF_EABT, GPCF_Fail|])

$[undefined_gen "skip"]
struct GPCFRecord = {gpf : GPCF, level : int}

val undefined_GPCFRecord : unit -> GPCFRecord

$[complete]
function undefined_GPCFRecord () = struct GPCFRecord { gpf = undefined_GPCF(), level = undefined_int() }

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum Fault = {
  Fault_None,
  Fault_AccessFlag,
  Fault_Alignment,
  Fault_Background,
  Fault_Domain,
  Fault_Permission,
  Fault_Translation,
  Fault_AddressSize,
  Fault_SyncExternal,
  Fault_SyncExternalOnWalk,
  Fault_SyncParity,
  Fault_SyncParityOnWalk,
  Fault_GPCFOnWalk,
  Fault_GPCFOnOutput,
  Fault_AsyncParity,
  Fault_AsyncExternal,
  Fault_TagCheck,
  Fault_Debug,
  Fault_TLBConflict,
  Fault_BranchTarget,
  Fault_HWUpdateAccessFlag,
  Fault_Lockdown,
  Fault_Exclusive,
  Fault_ICacheMaint
}

val undefined_Fault : unit -> Fault

$[complete]
function undefined_Fault () = internal_pick([|Fault_None, Fault_AccessFlag, Fault_Alignment, Fault_Background, Fault_Domain, Fault_Permission, Fault_Translation, Fault_AddressSize, Fault_SyncExternal, Fault_SyncExternalOnWalk, Fault_SyncParity, Fault_SyncParityOnWalk, Fault_GPCFOnWalk, Fault_GPCFOnOutput, Fault_AsyncParity, Fault_AsyncExternal, Fault_TagCheck, Fault_Debug, Fault_TLBConflict, Fault_BranchTarget, Fault_HWUpdateAccessFlag, Fault_Lockdown, Fault_Exclusive, Fault_ICacheMaint|])

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum ErrorState = {
  ErrorState_UC,
  ErrorState_UEU,
  ErrorState_UEO,
  ErrorState_UER,
  ErrorState_CE,
  ErrorState_Uncategorized,
  ErrorState_IMPDEF
}

val undefined_ErrorState : unit -> ErrorState

$[complete]
function undefined_ErrorState () = internal_pick([|ErrorState_UC, ErrorState_UEU, ErrorState_UEO, ErrorState_UER, ErrorState_CE, ErrorState_Uncategorized, ErrorState_IMPDEF|])

$[undefined_gen "skip"]
struct FaultRecord = {
  statuscode : Fault,
  access : AccessDescriptor,
  ipaddress : FullAddress,
  gpcf : GPCFRecord,
  paddress : FullAddress,
  gpcfs2walk : bool,
  s2fs1walk : bool,
  write : bool,
  s1tagnotdata : bool,
  tagaccess : bool,
  level : int,
  extflag : bits(1),
  secondstage : bool,
  assuredonly : bool,
  toplevel : bool,
  overlay : bool,
  dirtybit : bool,
  domain : bits(4),
  merrorstate : ErrorState,
  debugmoe : bits(4)
}

val undefined_FaultRecord : unit -> FaultRecord

$[complete]
function undefined_FaultRecord () = struct FaultRecord { statuscode = undefined_Fault(), access = undefined_AccessDescriptor(), ipaddress = undefined_FullAddress(), gpcf = undefined_GPCFRecord(), paddress = undefined_FullAddress(), gpcfs2walk = undefined_bool(), s2fs1walk = undefined_bool(), write = undefined_bool(), s1tagnotdata = undefined_bool(), tagaccess = undefined_bool(), level = undefined_int(), extflag = undefined_bitvector(1), secondstage = undefined_bool(), assuredonly = undefined_bool(), toplevel = undefined_bool(), overlay = undefined_bool(), dirtybit = undefined_bool(), domain = undefined_bitvector(4), merrorstate = undefined_ErrorState(), debugmoe = undefined_bitvector(4) }

$[undefined_gen "skip"]
struct PhysMemRetStatus = {
  statuscode : Fault,
  extflag : bits(1),
  merrorstate : ErrorState,
  store64bstatus : bits(64)
}

val undefined_PhysMemRetStatus : unit -> PhysMemRetStatus

$[complete]
function undefined_PhysMemRetStatus () = struct PhysMemRetStatus { statuscode = undefined_Fault(), extflag = undefined_bitvector(1), merrorstate = undefined_ErrorState(), store64bstatus = undefined_bitvector(64) }

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum Unpredictable = {
  Unpredictable_VMSR,
  Unpredictable_WBOVERLAPLD,
  Unpredictable_WBOVERLAPST,
  Unpredictable_LDPOVERLAP,
  Unpredictable_BASEOVERLAP,
  Unpredictable_DATAOVERLAP,
  Unpredictable_DEVPAGE2,
  Unpredictable_INSTRDEVICE,
  Unpredictable_RESCPACR,
  Unpredictable_RESMAIR,
  Unpredictable_S1CTAGGED,
  Unpredictable_S2RESMEMATTR,
  Unpredictable_RESTEXCB,
  Unpredictable_RESPRRR,
  Unpredictable_RESDACR,
  Unpredictable_RESVTCRS,
  Unpredictable_RESTnSZ,
  Unpredictable_RESTCF,
  Unpredictable_DEVICETAGSTORE,
  Unpredictable_OORTnSZ,
  Unpredictable_LARGEIPA,
  Unpredictable_ESRCONDPASS,
  Unpredictable_ILZEROIT,
  Unpredictable_ILZEROT,
  Unpredictable_BPVECTORCATCHPRI,
  Unpredictable_VCMATCHHALF,
  Unpredictable_VCMATCHDAPA,
  Unpredictable_WPMASKANDBAS,
  Unpredictable_WPBASCONTIGUOUS,
  Unpredictable_RESWPMASK,
  Unpredictable_WPMASKEDBITS,
  Unpredictable_RESBPWPCTRL,
  Unpredictable_BPNOTIMPL,
  Unpredictable_RESBPTYPE,
  Unpredictable_RESMDSELR,
  Unpredictable_BPNOTCTXCMP,
  Unpredictable_BPMATCHHALF,
  Unpredictable_BPMISMATCHHALF,
  Unpredictable_BPLINKINGDISABLED,
  Unpredictable_RESBPMASK,
  Unpredictable_BPMASK,
  Unpredictable_BPMASKEDBITS,
  Unpredictable_BPLINKEDADDRMATCH,
  Unpredictable_RESTARTALIGNPC,
  Unpredictable_RESTARTZEROUPPERPC,
  Unpredictable_ZEROUPPER,
  Unpredictable_ERETZEROUPPERPC,
  Unpredictable_A32FORCEALIGNPC,
  Unpredictable_SMD,
  Unpredictable_NONFAULT,
  Unpredictable_SVEZEROUPPER,
  Unpredictable_SVELDNFDATA,
  Unpredictable_SVELDNFZERO,
  Unpredictable_CHECKSPNONEACTIVE,
  Unpredictable_SMEZEROUPPER,
  Unpredictable_NVNV1,
  Unpredictable_Shareability,
  Unpredictable_AFUPDATE,
  Unpredictable_DBUPDATE,
  Unpredictable_IESBinDebug,
  Unpredictable_BADPMSFCR,
  Unpredictable_ZEROBTYPE,
  Unpredictable_EL2TIMESTAMP,
  Unpredictable_EL1TIMESTAMP,
  Unpredictable_RESERVEDNSxB,
  Unpredictable_WFxTDEBUG,
  Unpredictable_LS64UNSUPPORTED,
  Unpredictable_MISALIGNEDATOMIC,
  Unpredictable_CLEARERRITEZERO,
  Unpredictable_ALUEXCEPTIONRETURN,
  Unpredictable_IGNORETRAPINDEBUG,
  Unpredictable_DBGxVR_RESS,
  Unpredictable_PMUEVENTCOUNTER,
  Unpredictable_PMSCR_PCT,
  Unpredictable_CounterReservedForEL2,
  Unpredictable_BRBFILTRATE,
  Unpredictable_MOPSOVERLAP31,
  Unpredictable_STOREONLYTAGCHECKEDCAS,
  Unpredictable_RESTC
}

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum Constraint = {
  Constraint_NONE,
  Constraint_UNKNOWN,
  Constraint_UNDEF,
  Constraint_UNDEFEL0,
  Constraint_NOP,
  Constraint_TRUE,
  Constraint_FALSE,
  Constraint_DISABLED,
  Constraint_UNCOND,
  Constraint_COND,
  Constraint_ADDITIONAL_DECODE,
  Constraint_WBSUPPRESS,
  Constraint_FAULT,
  Constraint_LIMITED_ATOMICITY,
  Constraint_NVNV1_00,
  Constraint_NVNV1_01,
  Constraint_NVNV1_11,
  Constraint_EL1TIMESTAMP,
  Constraint_EL2TIMESTAMP,
  Constraint_OSH,
  Constraint_ISH,
  Constraint_NSH,
  Constraint_NC,
  Constraint_WT,
  Constraint_WB,
  Constraint_FORCE,
  Constraint_FORCENOSLCHECK,
  Constraint_MAPTOALLOCATED,
  Constraint_PMSCR_PCT_VIRT
}

val undefined_Constraint : unit -> Constraint

$[complete]
function undefined_Constraint () = internal_pick([|Constraint_NONE, Constraint_UNKNOWN, Constraint_UNDEF, Constraint_UNDEFEL0, Constraint_NOP, Constraint_TRUE, Constraint_FALSE, Constraint_DISABLED, Constraint_UNCOND, Constraint_COND, Constraint_ADDITIONAL_DECODE, Constraint_WBSUPPRESS, Constraint_FAULT, Constraint_LIMITED_ATOMICITY, Constraint_NVNV1_00, Constraint_NVNV1_01, Constraint_NVNV1_11, Constraint_EL1TIMESTAMP, Constraint_EL2TIMESTAMP, Constraint_OSH, Constraint_ISH, Constraint_NSH, Constraint_NC, Constraint_WT, Constraint_WB, Constraint_FORCE, Constraint_FORCENOSLCHECK, Constraint_MAPTOALLOCATED, Constraint_PMSCR_PCT_VIRT|])

val __UNKNOWN_Constraint : unit -> Constraint

$[complete]
function __UNKNOWN_Constraint () = undefined_Constraint()

register R0 : bits(64)

register R1 : bits(64)

register R2 : bits(64)

register R3 : bits(64)

register R4 : bits(64)

register R5 : bits(64)

register R6 : bits(64)

register R7 : bits(64)

register R8 : bits(64)

register R9 : bits(64)

register R10 : bits(64)

register R11 : bits(64)

register R12 : bits(64)

register R13 : bits(64)

register R14 : bits(64)

register R15 : bits(64)

register R16 : bits(64)

register R17 : bits(64)

register R18 : bits(64)

register R19 : bits(64)

register R20 : bits(64)

register R21 : bits(64)

register R22 : bits(64)

register R23 : bits(64)

register R24 : bits(64)

register R25 : bits(64)

register R26 : bits(64)

register R27 : bits(64)

register R28 : bits(64)

register R29 : bits(64)

register R30 : bits(64)

val read_gpr : forall ('n : Int), (0 <= 'n & 'n <= 30). int('n) -> bitvector(64)

$[complete]
function read_gpr n = {
    $[complete] match n {
      0 => R0,
      1 => R1,
      2 => R2,
      3 => R3,
      4 => R4,
      5 => R5,
      6 => R6,
      7 => R7,
      8 => R8,
      9 => R9,
      10 => R10,
      11 => R11,
      12 => R12,
      13 => R13,
      14 => R14,
      15 => R15,
      16 => R16,
      17 => R17,
      18 => R18,
      19 => R19,
      20 => R20,
      21 => R21,
      22 => R22,
      23 => R23,
      24 => R24,
      25 => R25,
      26 => R26,
      27 => R27,
      28 => R28,
      29 => R29,
      _ => R30
    }
}

val write_gpr : forall ('n : Int), (0 <= 'n & 'n <= 30).
  (int('n), bitvector(64)) -> unit

$[complete]
function write_gpr (n, v) = {
    $[complete] match n {
      0 => R0 = v,
      1 => R1 = v,
      2 => R2 = v,
      3 => R3 = v,
      4 => R4 = v,
      5 => R5 = v,
      6 => R6 = v,
      7 => R7 = v,
      8 => R8 = v,
      9 => R9 = v,
      10 => R10 = v,
      11 => R11 = v,
      12 => R12 = v,
      13 => R13 = v,
      14 => R14 = v,
      15 => R15 = v,
      16 => R16 = v,
      17 => R17 = v,
      18 => R18 = v,
      19 => R19 = v,
      20 => R20 = v,
      21 => R21 = v,
      22 => R22 = v,
      23 => R23 = v,
      24 => R24 = v,
      25 => R25 = v,
      26 => R26 = v,
      27 => R27 = v,
      28 => R28 = v,
      29 => R29 = v,
      _ => R30 = v
    }
}

val get_R : forall ('n : Int), (0 <= 'n & 'n <= 30). int('n) -> bitvector(64)

$[complete]
function get_R n = read_gpr(n)

val set_R : forall ('n : Int), (0 <= 'n & 'n <= 30).
  (int('n), bitvector(64)) -> unit

$[complete]
function set_R (n, v) = write_gpr(n, v)

overload _R = {get_R, set_R}

register _PC : bits(64)

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum BranchType = {
  BranchType_DIRCALL,
  BranchType_INDCALL,
  BranchType_ERET,
  BranchType_DBGEXIT,
  BranchType_RET,
  BranchType_DIR,
  BranchType_INDIR,
  BranchType_EXCEPTION,
  BranchType_TMFAIL,
  BranchType_RESET,
  BranchType_UNKNOWN
}

val undefined_BranchType : unit -> BranchType

$[complete]
function undefined_BranchType () = internal_pick([|BranchType_DIRCALL, BranchType_INDCALL, BranchType_ERET, BranchType_DBGEXIT, BranchType_RET, BranchType_DIR, BranchType_INDIR, BranchType_EXCEPTION, BranchType_TMFAIL, BranchType_RESET, BranchType_UNKNOWN|])

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum InterruptID = {
  InterruptID_PMUIRQ,
  InterruptID_COMMIRQ,
  InterruptID_CTIIRQ,
  InterruptID_COMMRX,
  InterruptID_COMMTX,
  InterruptID_CNTP,
  InterruptID_CNTHP,
  InterruptID_CNTHPS,
  InterruptID_CNTPS,
  InterruptID_CNTV,
  InterruptID_CNTHV,
  InterruptID_CNTHVS,
  InterruptID_PMBIRQ
}

let DefaultPARTID : PARTIDtype = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] integer_subrange(0, 15, 0)

let DefaultPMG : PMGtype = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] integer_subrange(0, 7, 0)

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum Regime = {Regime_EL3, Regime_EL30, Regime_EL2, Regime_EL20, Regime_EL10}

val undefined_Regime : unit -> Regime

$[complete]
function undefined_Regime () = internal_pick([|Regime_EL3, Regime_EL30, Regime_EL2, Regime_EL20, Regime_EL10|])

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum TGx = {TGx_4KB, TGx_16KB, TGx_64KB}

val undefined_TGx : unit -> TGx

$[complete]
function undefined_TGx () = internal_pick([|TGx_4KB, TGx_16KB, TGx_64KB|])

$[undefined_gen "skip"]
struct S1TTWParams = {
  ha : bits(1),
  hd : bits(1),
  tbi : bits(1),
  tbid : bits(1),
  nfd : bits(1),
  e0pd : bits(1),
  d128 : bits(1),
  aie : bits(1),
  mair2 : MAIRType,
  ds : bits(1),
  ps : bits(3),
  txsz : bits(6),
  epan : bits(1),
  dct : bits(1),
  nv1 : bits(1),
  cmow : bits(1),
  pnch : bits(1),
  disch : bits(1),
  haft : bits(1),
  mtx : bits(1),
  skl : bits(2),
  pie : bits(1),
  pir : S1PIRType,
  pire0 : S1PIRType,
  emec : bits(1),
  amec : bits(1),
  t0sz : bits(3),
  t1sz : bits(3),
  uwxn : bits(1),
  tgx : TGx,
  irgn : bits(2),
  orgn : bits(2),
  sh : bits(2),
  hpd : bits(1),
  ee : bits(1),
  wxn : bits(1),
  ntlsmd : bits(1),
  dc : bits(1),
  sif : bits(1),
  mair : MAIRType
}

$[undefined_gen "skip"]
struct S2TTWParams = {
  ha : bits(1),
  hd : bits(1),
  sl2 : bits(1),
  ds : bits(1),
  d128 : bits(1),
  sw : bits(1),
  nsw : bits(1),
  sa : bits(1),
  nsa : bits(1),
  ps : bits(3),
  txsz : bits(6),
  fwb : bits(1),
  cmow : bits(1),
  skl : bits(2),
  s2pie : bits(1),
  s2pir : S2PIRType,
  tl0 : bits(1),
  tl1 : bits(1),
  assuredonly : bits(1),
  haft : bits(1),
  emec : bits(1),
  s : bits(1),
  t0sz : bits(4),
  tgx : TGx,
  sl0 : bits(2),
  irgn : bits(2),
  orgn : bits(2),
  sh : bits(2),
  ee : bits(1),
  ptw : bits(1),
  vm : bits(1)
}

$[undefined_gen "skip"]
struct TLBContext = {
  ss : SecurityState,
  regime : Regime,
  vmid : bits(16),
  asid : bits(16),
  nG : bits(1),
  ipaspace : PASpace,
  includes_s1_name : bool,
  includes_s2_name : bool,
  includes_gpt_name : bool,
  ia : bits(64),
  tg : TGx,
  cnp : bits(1),
  level : int,
  isd128 : bool,
  xs : bits(1)
}

val undefined_TLBContext : unit -> TLBContext

$[complete]
function undefined_TLBContext () = struct TLBContext { ss = undefined_SecurityState(), regime = undefined_Regime(), vmid = undefined_bitvector(16), asid = undefined_bitvector(16), nG = undefined_bitvector(1), ipaspace = undefined_PASpace(), includes_s1_name = undefined_bool(), includes_s2_name = undefined_bool(), includes_gpt_name = undefined_bool(), ia = undefined_bitvector(64), tg = undefined_TGx(), cnp = undefined_bitvector(1), level = undefined_int(), isd128 = undefined_bool(), xs = undefined_bitvector(1) }

$[undefined_gen "skip"]
struct AddressDescriptor = {
  fault : FaultRecord,
  memattrs : MemoryAttributes,
  paddress : FullAddress,
  tlbcontext : TLBContext,
  s1assured : bool,
  s2fs1mro : bool,
  mecid : bits(16),
  vaddress : bits(64)
}

val undefined_AddressDescriptor : unit -> AddressDescriptor

$[complete]
function undefined_AddressDescriptor () = struct AddressDescriptor { fault = undefined_FaultRecord(), memattrs = undefined_MemoryAttributes(), paddress = undefined_FullAddress(), tlbcontext = undefined_TLBContext(), s1assured = undefined_bool(), s2fs1mro = undefined_bool(), mecid = undefined_bitvector(16), vaddress = undefined_bitvector(64) }

$[undefined_gen "forbid"]
struct TranslationInfo = {
  regime : Regime,
  vmid : option(bits(16)),
  asid : option(bits(16)),
  va : bits(64),
  s1level : option(int),
  s2info : option((bits(64), int)),
  s1params : option(S1TTWParams),
  s2params : option(S2TTWParams),
  memattrs : MemoryAttributes
}

register InGuardedPage : bool

register BTypeNext : bits(2)

let MAX_VL : int(2048) = 2048

type MAX_VL : Int = 2048

type MAX_PL : Int = 256

register _Z : vector(32, bits(MAX_VL))

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum SMEExceptionType = {
  SMEExceptionType_AccessTrap,
  SMEExceptionType_Streaming,
  SMEExceptionType_NotStreaming,
  SMEExceptionType_InactiveZA,
  SMEExceptionType_InaccessibleZT0
}

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum GCSInstruction = {
  GCSInstType_PRET,
  GCSInstType_POPM,
  GCSInstType_PRETAA,
  GCSInstType_PRETAB,
  GCSInstType_SS1,
  GCSInstType_SS2,
  GCSInstType_POPCX,
  GCSInstType_POPX
}

val undefined_GCSInstruction : unit -> GCSInstruction

$[complete]
function undefined_GCSInstruction () = internal_pick([|GCSInstType_PRET, GCSInstType_POPM, GCSInstType_PRETAA, GCSInstType_PRETAB, GCSInstType_SS1, GCSInstType_SS2, GCSInstType_POPCX, GCSInstType_POPX|])

$[undefined_gen "skip"]
struct TMState = {
  depth : int,
  Rt : int,
  nPC : bits(64),
  X : vector(31, bits(64)),
  Z : vector(32, bits(MAX_VL)),
  P : vector(16, bits(MAX_PL)),
  FFR : bits(MAX_PL),
  SP : bits(64),
  FPCR : bits(64),
  FPSR : bits(64),
  ICC_PMR_EL1 : bits(64),
  GCSPR_ELx : bits(64),
  nzcv : bits(4),
  D : bits(1),
  A : bits(1),
  I : bits(1),
  F : bits(1)
}

val undefined_TMState : unit -> TMState

$[complete]
function undefined_TMState () = struct TMState { depth = undefined_int(), Rt = undefined_int(), nPC = undefined_bitvector(64), X = undefined_vector(31, undefined_bitvector(64)), Z = undefined_vector(32, undefined_bitvector(2048)), P = undefined_vector(16, undefined_bitvector(256)), FFR = undefined_bitvector(256), SP = undefined_bitvector(64), FPCR = undefined_bitvector(64), FPSR = undefined_bitvector(64), ICC_PMR_EL1 = undefined_bitvector(64), GCSPR_ELx = undefined_bitvector(64), nzcv = undefined_bitvector(4), D = undefined_bitvector(1), A = undefined_bitvector(1), I = undefined_bitvector(1), F = undefined_bitvector(1) }

register TSTATE : TMState

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum TMFailure = {
  TMFailure_CNCL,
  TMFailure_DBG,
  TMFailure_ERR,
  TMFailure_NEST,
  TMFailure_SIZE,
  TMFailure_MEM,
  TMFailure_TRIVIAL,
  TMFailure_IMP
}

register SPESampleInFlight : bool

register SPESampleClass : bits(2)

register SPESampleSubclass : bits(8)

register SPESampleSubclassValid : bool

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum ExtendType = {
  ExtendType_SXTB,
  ExtendType_SXTH,
  ExtendType_SXTW,
  ExtendType_SXTX,
  ExtendType_UXTB,
  ExtendType_UXTH,
  ExtendType_UXTW,
  ExtendType_UXTX
}

val undefined_ExtendType : unit -> ExtendType

$[complete]
function undefined_ExtendType () = internal_pick([|ExtendType_SXTB, ExtendType_SXTH, ExtendType_SXTW, ExtendType_SXTX, ExtendType_UXTB, ExtendType_UXTH, ExtendType_UXTW, ExtendType_UXTX|])

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum ShiftType = {ShiftType_LSL, ShiftType_LSR, ShiftType_ASR, ShiftType_ROR}

val undefined_ShiftType : unit -> ShiftType

$[complete]
function undefined_ShiftType () = internal_pick([|ShiftType_LSL, ShiftType_LSR, ShiftType_ASR, ShiftType_ROR|])

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum LogicalOp = {LogicalOp_AND, LogicalOp_EOR, LogicalOp_ORR}

val undefined_LogicalOp : unit -> LogicalOp

$[complete]
function undefined_LogicalOp () = internal_pick([|LogicalOp_AND, LogicalOp_EOR, LogicalOp_ORR|])

$[undefined_gen "skip"]
$[no_enum_number_conversions]
enum ImmediateOp = {
  ImmediateOp_MOVI,
  ImmediateOp_MVNI,
  ImmediateOp_ORR,
  ImmediateOp_BIC
}

val undefined_ImmediateOp : unit -> ImmediateOp

$[complete]
function undefined_ImmediateOp () = internal_pick([|ImmediateOp_MOVI, ImmediateOp_MVNI, ImmediateOp_ORR, ImmediateOp_BIC|])

register Branchtypetaken : BranchType

register __BranchTaken : bool

register __highest_el_aarch32 : bool

let CFG_MPAM_none : bits(4) = 0b0000

let CFG_MPAM_frac_none : bits(4) = 0b0000

val undefined_HCR_EL2_Type : unit -> HCR_EL2_Type

$[complete]
function undefined_HCR_EL2_Type () = struct HCR_EL2_Type { bits = undefined_bitvector(64) }

$[fix_location]
val _get_HCR_EL2_Type_E2H : HCR_EL2_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_HCR_EL2_Type_E2H v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 34, 34)

overload _mod_E2H = {_get_HCR_EL2_Type_E2H}

$[fix_location]
val _get_HCR_EL2_Type_TGE : HCR_EL2_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_HCR_EL2_Type_TGE v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 27, 27)

overload _mod_TGE = {_get_HCR_EL2_Type_TGE}

register HCR_EL2 : HCR_EL2_Type

val HaveAArch64 : unit -> bool

$[complete]
function HaveAArch64 () = {
    return($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool(IsFeatureImplemented(FEAT_AA64EL0), IsFeatureImplemented(FEAT_AA64EL1)), IsFeatureImplemented(FEAT_AA64EL2)), IsFeatureImplemented(FEAT_AA64EL3)))
}

val HaveSecureEL2Ext : unit -> bool

$[complete]
function HaveSecureEL2Ext () = {
    return(IsFeatureImplemented(FEAT_SEL2))
}

val HaveVirtHostExt : unit -> bool

$[complete]
function HaveVirtHostExt () = {
    return(IsFeatureImplemented(FEAT_VHE))
}

val undefined_SCR_EL3_Type : unit -> SCR_EL3_Type

$[complete]
function undefined_SCR_EL3_Type () = struct SCR_EL3_Type { bits = undefined_bitvector(64) }

$[fix_location]
val _get_SCR_EL3_Type_EEL2 : SCR_EL3_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_SCR_EL3_Type_EEL2 v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 18, 18)

overload _mod_EEL2 = {_get_SCR_EL3_Type_EEL2}

$[fix_location]
val _get_SCR_EL3_Type_GCSEn : SCR_EL3_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_SCR_EL3_Type_GCSEn v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 39, 39)

$[fix_location]
val _get_HCRX_EL2_Type_GCSEn : HCRX_EL2_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_HCRX_EL2_Type_GCSEn v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 22, 22)

overload _mod_GCSEn = {_get_SCR_EL3_Type_GCSEn}

overload _mod_GCSEn = {_get_HCRX_EL2_Type_GCSEn}

$[fix_location]
val _get_SCR_EL3_Type_HXEn : SCR_EL3_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_SCR_EL3_Type_HXEn v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 38, 38)

overload _mod_HXEn = {_get_SCR_EL3_Type_HXEn}

$[fix_location]
val _get_SCR_EL3_Type_NSE : SCR_EL3_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_SCR_EL3_Type_NSE v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 62, 62)

overload _mod_NSE = {_get_SCR_EL3_Type_NSE}

register SCR_EL3 : SCR_EL3_Type

val HaveAArch32EL : bitvector(2) -> bool

$[complete]
function HaveAArch32EL el = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL0)

val HaveEL : bitvector(2) -> bool

$[complete]
function HaveEL el = true

val ELStateUsingAArch32K : forall ('secure : Bool).
  (bitvector(2), bool('secure)) -> (bool, bool)

$[complete]
function ELStateUsingAArch32K (el, secure) = {
    if not_bool(HaveAArch32EL(el)) then {
        return((true, false))
    } else if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(secure, $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL2)) then {
        return((true, false))
    } else if not_bool(HaveAArch64()) then {
        return((true, true))
    } else ();
    var aarch32 : bool = __UNKNOWN_boolean();
    var known : bool = true;
    let aarch32_below_el3 : bool = $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveEL(EL3), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool(not_bool(secure), not_bool(HaveSecureEL2Ext())), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_SCR_EL3_Type_EEL2(SCR_EL3), 0b0))), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_SCR_EL3_Type_RW(SCR_EL3), 0b0));
    let aarch32_at_el1 : bool = $[overloaded { "name" = "|", "is_infix" = true }] or_bool(aarch32_below_el3, $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveEL(EL2), $[overloaded { "name" = "|", "is_infix" = true }] or_bool(not_bool(secure), $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveSecureEL2Ext(), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_SCR_EL3_Type_EEL2(SCR_EL3), 0b1)))), not_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveVirtHostExt(), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(_get_HCR_EL2_Type_E2H(HCR_EL2), _get_HCR_EL2_Type_TGE(HCR_EL2)), 0b11)))), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_HCR_EL2_Type_RW(HCR_EL2), 0b0)));
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL0), not_bool(aarch32_at_el1)) then {
        if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL0) then {
            aarch32 = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.nRW, 0b1)
        } else {
            known = false
        }
    } else {
        aarch32 = $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool(aarch32_below_el3, $[overloaded { "name" = "!=", "is_infix" = true }] neq_bits(el, EL3)), $[overloaded { "name" = "&", "is_infix" = true }] and_bool(aarch32_at_el1, $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL1), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL0))))
    };
    if not_bool(known) then {
        aarch32 = __UNKNOWN_boolean()
    };
    return((known, aarch32))
}

val ELStateUsingAArch32 : forall ('secure : Bool).
  (bitvector(2), bool('secure)) -> bool

$[complete]
function ELStateUsingAArch32 (el, secure) = {
    var aarch32 : bool = undefined_bool();
    var known : bool = undefined_bool();
    (known, aarch32) = ELStateUsingAArch32K(el, secure);
    assert(known, "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:3453.16-3453.17");
    return(aarch32)
}

val undefined_SCR_Type : unit -> SCR_Type

$[complete]
function undefined_SCR_Type () = struct SCR_Type { bits = undefined_bitvector(32) }

register SCR : SCR_Type

val SCR_GEN_read : unit -> SCRType

$[complete]
function SCR_GEN_read () = {
    assert(HaveEL(EL3), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:3479.22-3479.23");
    var r : bits(64) = undefined_bitvector(64);
    if not_bool(HaveAArch64()) then {
        r = $[overloaded { "name" = "ZeroExtend", "is_infix" = false }] ZeroExtend0(SCR.bits, 64)
    } else {
        r = SCR_EL3.bits
    };
    return(Mk_SCRType(r))
}

val HaveStatisticalProfilingv1p2 : unit -> bool

$[complete]
function HaveStatisticalProfilingv1p2 () = {
    return(IsFeatureImplemented(FEAT_SPEv1p2))
}

val HighestEL : unit -> bitvector(2)

$[complete]
function HighestEL () = {
    if HaveEL(EL3) then {
        return(EL3)
    } else if HaveEL(EL2) then {
        return(EL2)
    } else {
        return(EL1)
    }
}

register __apply_effective_shareability : bool = true

register __cpy_mops_option_a_supported : bool = true

register __cpyf_mops_option_a_supported : bool = true

register __empam_force_ns_RAO : bool = false

register __empam_force_ns_implemented : bool = false

register __empam_sdeflt_implemented : bool = false

register __empam_tidr_implemented : bool = false

register __feat_rpres : bool = true

register __has_sme_priority_control : bool = true

register __isb_is_branch : bool = true

register __mpam_frac : bits(4) = CFG_MPAM_frac_none

register __mpam_major : bits(4) = CFG_MPAM_none

register __mte_implemented : bits(4) = 0b0010

register __set_mops_option_a_supported : bool = true

register __setg_mops_option_a_supported : bool = true

register __sme_only : bool = false

val HasArchVersion : ArchVersion -> bool

$[complete]
function HasArchVersion version = true

val ImpDefBool : string -> bool

$[complete]
function ImpDefBool x = {
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "the PE resets into EL2 or EL3") then {
        return($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(EL2, HighestEL()), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(EL3, HighestEL())))
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "the PE resets into EL1") then {
        return($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(EL1, HighestEL()))
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "the PE resets into EL2") then {
        return($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(EL2, HighestEL()))
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "the PE resets into EL3") then {
        return($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(EL3, HighestEL()))
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "IMPLEMENTED_ITD") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "IMPLEMENTED_CP15BEN") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "in a system that supports only a single Security state") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "access is Secure, in a system that supports two Security states") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "GICD_CTLR.DS==0, Secure access") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has FP16 extension") then {
        return(FEAT_FP16_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Edge-triggered SError") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "AMEVCNTR1[m] is fixed") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "AMEVCNTR1_EL0[m] is fixed") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has LRCPC3 support") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "accessed from EL0") then {
        return($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL0))
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Highest EL using AArch64") then {
        return(not_bool(__highest_el_aarch32))
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "PE can reset into AArch64 state") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "PE can reset into AArch32 state") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "IMPLEMENTED_FPSCR.LEN,STRIDE as RAZ") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "System register access to the PE Trace Unit registers is implemented") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "AArch32 floating-point is implemented") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "the implementation includes a PMU event export bus") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Edge-triggered SError") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Support trapping of floating-point exceptions") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "IMPLEMENTED_trapping of floating-point exceptions") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has 16-bit VMID") then {
        return(FEAT_VMID16_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "DC_ZVA tag fault reported with lowest faulting address") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "When PoC is before any level of cache, data cache maintenance operations are NOP") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "DCIMVAC generates watchpoint") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Trapped by MDCR_EL2.TDOSA") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Trapped by MDCR_EL3.TDOSA") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Trapped by HDCR.TDOSA") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "EL3 trap priority when SDD == '1'") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Address Size Fault on LPA descriptor bits [15:12]") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "ID_MMFR5_EL1 trapped by HCR_EL2.TID3") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "ID_MMFR5 trapped by HCR.TID3") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "ID_MMFR5 trapped by HCR_EL2.TID3") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has Trace Architecture functionality") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Reserved Control Space Supported") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Reserved Control Space Traps Supported") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Reserved Control Space EL0 Trapped") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Illegal Execution State on return to AArch32") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Floating-Point Traps Information") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Condition valid for trapped T32") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Translation fault on misprogrammed contiguous bit") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Virtual SError syndrome valid") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Have CRC extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Report I-cache maintenance fault in IFSR") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Permission fault on EL0 IC_IVAU execution") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "UNDEF unallocated CP15 access at EL0") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Align PC on illegal exception return") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "EL from SPSR on illegal exception return") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has SHA1 Crypto instructions") then {
        return(FEAT_SHA1_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has SHA256 Crypto instructions") then {
        return(FEAT_SHA256_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has 128-bit form of PMULL instructions") then {
        return($[overloaded { "name" = "&", "is_infix" = true }] and_bool(FEAT_AES_IMPLEMENTED, FEAT_PMULL_IMPLEMENTED))
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "vector instructions set TFV to 1") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "JOSCR UNDEFINED at EL0") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "JMCR UNDEFINED at EL0") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "JIDR UNDEFINED at EL0") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has accumulate FP16 product into FP32 extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has Dot Product extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has SHA512 Crypto instructions") then {
        return(FEAT_SHA512_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has SHA3 Crypto instructions") then {
        return(FEAT_SHA3_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has SM3 Crypto instructions") then {
        return(FEAT_SM3_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has SM4 Crypto instructions") then {
        return(FEAT_SM4_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "CPY* instructions use Option A") then {
        return(__cpy_mops_option_a_supported)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "CPYF* instructions use Option A") then {
        return(__cpyf_mops_option_a_supported)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "SET* instructions use Option A") then {
        return(__set_mops_option_a_supported)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "SETG* instructions use Option A") then {
        return(__setg_mops_option_a_supported)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has PMUv3 threshold extension") then {
        return(FEAT_PMUv3_TH_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has PMUv3 fixed-function instruction counter") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has Flag manipulate extension") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has Nested Virtualization") then {
        return(FEAT_NV_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has support for Enhanced Nested Virtualization") then {
        return(FEAT_NV2_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "BBM level 1 or 2 support nT bit causes Translation Fault") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Apply effective shareability at stage 1") then {
        return(__apply_effective_shareability)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has MPAM extension") then {
        return(FEAT_MPAM_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has enhanced MPAMv0p1 extension") then {
        return($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(__mpam_major, 0b0000), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(__mpam_frac, 0b0001)))
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has enhanced MPAMv1p1 extension") then {
        return($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(__mpam_major, 0b0001), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(__mpam_frac, 0b0001)))
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has EMPAM SDEFLT") then {
        return(__empam_sdeflt_implemented)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has EMPAM FORCE_NS") then {
        return(__empam_force_ns_implemented)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "EMPAM FORCE_NS is RAO") then {
        return(__empam_force_ns_RAO)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has EMPAM TIDR") then {
        return(__empam_tidr_implemented)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has AArch32 hierarchical permission disables") then {
        return(FEAT_AA32HPD_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has enhanced PAC functionality") then {
        return(FEAT_EPAC_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has enhanced PAC 2 functionality") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has FPAC functionality") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has FPAC Combined functionality") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has MTE extension") then {
        return($[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(__mte_implemented), $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(0b0001)))
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has MTE2 extension") then {
        return($[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(__mte_implemented), $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(0b0010)))
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has MTE Asynchronous Faulting extension") then {
        return(FEAT_MTE4_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has Store-only Tag Checking support") then {
        return(FEAT_MTE_STORE_ONLY_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has CLRBHB instruction") then {
        return(FEAT_CLRBHB_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "SPE PAT for tag unchecked access zero") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "SPE non-tbi tag is zero") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has AArch64 DGH extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has Performance Monitors extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has RNG extension") then {
        return(FEAT_RNG_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has Small Translation Table extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Secure-only implementation") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Non-secure only implementation") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "OS Double Lock is implemented") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Have Common Short Sequence Compression instructions extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Have SVE ISA") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Have SVE FP32 Matrix Multiply extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Have SVE FP64 Matrix Multiply extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Have SVE2 AES extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Have SVE2 128 bit PMULL extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Have SVE2 SHA3 extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Have SVE2 SHA256 extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Have SVE2 SHA512 extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Have SVE2 SM4 extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Have SVE2 SM3 extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Have SVE2GF  extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Have SVE2.1 extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Have SME extension") then {
        return(FEAT_SME_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "SME only") then {
        return(__sme_only)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has SME priority control") then {
        return(__has_sme_priority_control)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Have SME FA64 extension") then {
        return(FEAT_SME_FA64_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "No tag checking of SME LDR & STR instructions") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Shared SMCU") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "MPAMSM_EL1 label precedence") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Have EBF16 extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Have SME2 extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Have SME2.1 extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Have SME2.1 half-precision floating-point instructions") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Have non-widening BFloat16 instructions") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has Transactional Memory extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Memory Region does not support Transactional access") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has AArch64 BFloat16 extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has TWED extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has AArch32 BFloat16 extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has AArch64 Int8 Mat Mul extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has AArch32 Int8 Mat Mul extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "ID_MMFR4_EL1 trapped by HCR_EL2.TID3") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "ID_ISAR6_EL1 trapped by HCR_EL2.TID3") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "ID_AA64MMFR4_EL1 trapped by HCR_EL2.TID3") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "ID_AA64SMFR0_EL1 trapped by HCR_EL2.TID3") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has Branch Record Buffer Extension") then {
        return(FEAT_BRBE_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "ISB generates Branch records") then {
        return(__isb_is_branch)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has BRBEv1p1 extension") then {
        return(FEAT_BRBEv1p1_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "ID_AA64ZFR0_EL1 trapped by HCR_EL2.TID3") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "ID_DFR1_EL1 trapped by HCR_EL2.TID3") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "ID_DFR1 trapped by HCR.TID3") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "ID_PFR2_EL1 trapped by HCR_EL2.TID3") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Unallocated encodings trapped by HCR_EL2.TID3") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Report abort using Long-descriptor format") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Fault on TxSZ value above maximum") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Fault on TxSZ value below minimum") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has 52-bit IPA and PA support") then {
        return(FEAT_LPA2_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has 56-bit PA support") then {
        return(FEAT_D128_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has 56-bit VA support") then {
        return(FEAT_LVA3_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has 128-bit Descriptor support") then {
        return(FEAT_D128_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has S1 Permission Indirection support") then {
        return(FEAT_S1PIE_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has S1 Permission Overlay support") then {
        return(FEAT_S1POE_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has S2 Permission Indirection support") then {
        return(FEAT_S2PIE_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has S2 Permission Overlay support") then {
        return(FEAT_S2POE_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has Translation Hardening Extension") then {
        return(FEAT_THE_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has LSE128") then {
        return(FEAT_LSE128_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has SysReg128") then {
        return(FEAT_SYSREG128_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has SysInstr128") then {
        return(FEAT_SYSINSTR128_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Arch has TCR2") then {
        return(FEAT_TCR2_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Arch has SCTLR2") then {
        return(FEAT_SCTLR2_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has 4K Translation Granule") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has 16K Translation Granule") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has 64K Translation Granule") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has Stage 2 4K Translation Granule") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has Stage 2 16K Translation Granule") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has Stage 2 64K Translation Granule") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has PAN3 extension") then {
        return(FEAT_PAN3_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "SCR_EL3.SIF affects EPAN") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has MTE3 extension") then {
        return(FEAT_MTE3_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has MTE Asymmetric Faults extension") then {
        return(FEAT_MTE4_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has MTE tag access permission extension") then {
        return(FEAT_MTE_PERM_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has Load Store 64-Byte instruction support") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Memory location supports ST64B and LD64B") then {
        return(FEAT_LS64_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has Store 64-Byte with return instruction support") then {
        return(FEAT_LS64_V_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has Store 64-Byte EL0 with return instruction support") then {
        return(FEAT_LS64_ACCDATA_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has increased Reciprocal Estimate and Square Root Estimate precision support") then {
        return(__feat_rpres)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has SPEv1p1 extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "SPE SyncExternal as SError") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "SPE async External abort") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has Implicit Error Synchronization Barrier before Exception") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "SPE TTW fault External abort") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has SPEv1p2 extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event [x] is not implemented, or filtering on event [x] is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 63 is not implemented, or filtering on event 63 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 62 is not implemented, or filtering on event 62 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 61 is not implemented, or filtering on event 61 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 60 is not implemented, or filtering on event 60 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 59 is not implemented, or filtering on event 59 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 58 is not implemented, or filtering on event 58 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 57 is not implemented, or filtering on event 57 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 56 is not implemented, or filtering on event 56 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 55 is not implemented, or filtering on event 55 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 54 is not implemented, or filtering on event 54 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 53 is not implemented, or filtering on event 53 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 52 is not implemented, or filtering on event 52 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 51 is not implemented, or filtering on event 51 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 50 is not implemented, or filtering on event 50 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 49 is not implemented, or filtering on event 49 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 48 is not implemented, or filtering on event 48 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 31 is not implemented, or filtering on event 31 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 30 is not implemented, or filtering on event 30 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 29 is not implemented, or filtering on event 29 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 28 is not implemented, or filtering on event 28 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 27 is not implemented, or filtering on event 27 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 26 is not implemented, or filtering on event 26 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 25 is not implemented, or filtering on event 25 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 24 is not implemented, or filtering on event 24 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 23 is not implemented, or filtering on event 23 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 22 is not implemented, or filtering on event 22 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 21 is not implemented, or filtering on event 21 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 20 is not implemented, or filtering on event 20 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 19 is not implemented, or filtering on event 19 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 18 is not implemented, or filtering on event 18 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 17 is not implemented, or filtering on event 17 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 16 is not implemented, or filtering on event 16 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 15 is not implemented, or filtering on event 15 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 14 is not implemented, or filtering on event 14 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 13 is not implemented, or filtering on event 13 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 12 is not implemented, or filtering on event 12 is not supported") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "SPE get prev br if not br") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "SPE prev br on eret") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "SPE prev br on isb") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "SPE prev br on exception") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "SPE 16bit counters") then {
        return(HaveStatisticalProfilingv1p2())
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "filtering on event 2 is optionally supported") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "filtering on event 4 is optionally supported") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "filtering on event 8 is optionally supported") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "filtering on event 9 is optionally supported") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "filtering on event 10 is optionally supported") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 8 is implemented") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 9 is implemented") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 10 is implemented") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 19 is implemented") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 20 is implemented") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 21 is implemented") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 22 is implemented") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "event 23 is implemented") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has SPEv1p4 extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has SPE_FDS extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has RME extension") then {
        return(FEAT_RME_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "GPC Fault on DC operations") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Realm EL2&0 regime affects EPAN") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has feature WFxT") then {
        return(FEAT_WFxT_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has large 52-bit PA/IPA support") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has Enhanced Counter Virtualization extension") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has large 52-bit VA support") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "the PE supports sampling of speculative instructions") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Debug has Software Lock") then {
        return(not_bool(HasArchVersion(v8Ap4)))
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "External abort signaled in-band synchronously") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "PMU has Software Lock") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "CTI has Software Lock") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has PAC QARMA3 functionality") then {
        return(FEAT_PACQARMA3_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has PAC QARMA5 functionality") then {
        return(FEAT_PACQARMA5_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has PAC IMP functionality") then {
        return(not_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool(FEAT_PACQARMA3_IMPLEMENTED, FEAT_PACQARMA5_IMPLEMENTED)))
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has PAC QARMA3 Auth functionality") then {
        return(FEAT_PACQARMA3_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has PAC QARMA3 Generic functionality") then {
        return(FEAT_PACQARMA3_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has PAC QARMA5 Auth functionality") then {
        return(FEAT_PACQARMA5_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has PAC QARMA5 Generic functionality") then {
        return(FEAT_PACQARMA5_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has PAC IMPDEF Auth functionality") then {
        return(FEAT_PACIMP_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has PAC IMPDEF Generic functionality") then {
        return(FEAT_PACIMP_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Bit 55 determines the size of the PAC field") then {
        return(FEAT_CONSTPACFIELD_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "FEAT_LSE2: access is atomic") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has Generic Counter Scaling support") then {
        return(FEAT_CNTSC_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "No tag checking of SIMD&FP loads and stores in Streaming SVE mode") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "No tag checking of ZA loads and stores") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has MTE4 extension") then {
        return(FEAT_MTE4_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Has Canonical Tag Checking support") then {
        return(FEAT_MTE_CANONICAL_TAGS_IMPLEMENTED)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor is implemented for counter 0") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor is implemented for counter 1") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor is implemented for counter 2") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor is implemented for counter 3") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor is implemented for counter 4") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor is implemented for counter 5") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor is implemented for counter 6") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor is implemented for counter 7") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor is implemented for counter 8") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor is implemented for counter 9") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor is implemented for counter 10") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor is implemented for counter 11") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor is implemented for counter 12") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor is implemented for counter 13") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor is implemented for counter 14") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor is implemented for counter 15") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor offset is implemented for counter 0") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor offset is implemented for counter 1") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor offset is implemented for counter 2") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor offset is implemented for counter 3") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor offset is implemented for counter 4") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor offset is implemented for counter 5") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor offset is implemented for counter 6") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor offset is implemented for counter 7") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor offset is implemented for counter 8") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor offset is implemented for counter 9") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor offset is implemented for counter 10") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor offset is implemented for counter 11") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor offset is implemented for counter 12") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor offset is implemented for counter 13") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor offset is implemented for counter 14") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "G1 activity monitor offset is implemented for counter 15") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "No fault generated for DC operations if PoC is before any level of cache") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "No fault generated for DC operations if PoU is before any level of cache") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Generate access flag fault on IC/DC operations") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Generate translation fault on IC operations") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Generate access flag fault on IC operations") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Generate address size fault on IC operations") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "IC_IVAU generates Permission fault at EL0 without read permission") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Instruction Cache needs translation") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "reset into AArch32") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Memory system does not supports PoP") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Memory system does not supports PoDP") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Arch has AIE") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "read") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "written") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "PFAR_ELx is valid") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "Apply granule protection check on DC to PoE") then {
        return(false)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "IMPLEMENTED_trapping of Input Denormal floating-point exceptions") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "IMPLEMENTED_trapping of Inexact floating-point exceptions") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "IMPLEMENTED_trapping of Underflow floating-point exceptions") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "IMPLEMENTED_trapping of Overflow floating-point exceptions") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "IMPLEMENTED_trapping of Divide by Zero floating-point exceptions") then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_string(x, "IMPLEMENTED_trapping of Invalid Operation floating-point exceptions") then {
        return(true)
    } else {
        $[overloaded { "name" = "println", "is_infix" = false }] print_endline($[overloaded { "name" = "++", "is_infix" = true }] append_str(x, "is an unrecognized IMPLEMENTATION_DEFINED boolean"));
        assert(false, "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/impdefs.sail:694.20-694.21");
        exit(())
    }
}

val __IMPDEF_boolean : string -> bool

$[complete]
function __IMPDEF_boolean x = {
    return(ImpDefBool(x))
}

val IsSecureBelowEL3 : unit -> bool

$[complete]
function IsSecureBelowEL3 () = {
    if HaveEL(EL3) then {
        return($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_SCRType_NS(SCR_GEN_read()), 0b0))
    } else if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveEL(EL2), $[overloaded { "name" = "|", "is_infix" = true }] or_bool(not_bool(HaveSecureEL2Ext()), not_bool(HaveAArch64()))) then {
        return(false)
    } else {
        return(__IMPDEF_boolean("Secure-only implementation"))
    }
}

val ELUsingAArch32 : bitvector(2) -> bool

$[complete]
function ELUsingAArch32 el = {
    return(ELStateUsingAArch32(el, IsSecureBelowEL3()))
}

register __max_implemented_smeveclen : int = 512

val SecureOnlyImplementation : unit -> bool

$[complete]
function SecureOnlyImplementation () = {
    return(__IMPDEF_boolean("Secure-only implementation"))
}

val IsSecureEL2Enabled : unit -> bool

$[complete]
function IsSecureEL2Enabled () = {
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveEL(EL2), HaveSecureEL2Ext()) then {
        if HaveEL(EL3) then {
            if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(not_bool(ELUsingAArch32(EL3)), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_SCR_EL3_Type_EEL2(SCR_EL3), 0b1)) then {
                return(true)
            } else {
                return(false)
            }
        } else {
            return(SecureOnlyImplementation())
        }
    } else {
        return(false)
    }
}

val EL2Enabled : unit -> bool

$[complete]
function EL2Enabled () = {
    return($[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveEL(EL2), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool(not_bool(HaveEL(EL3)), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_SCRType_NS(SCR_GEN_read()), 0b1)), IsSecureEL2Enabled())))
}

val HaveAArch32 : unit -> bool

$[complete]
function HaveAArch32 () = true

val UsingAArch32 : unit -> bool

$[complete]
function UsingAArch32 () = {
    let aarch32 : bool = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.nRW, 0b1);
    if not_bool(HaveAArch32()) then {
        assert(not_bool(aarch32), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:4029.32-4029.33")
    };
    if not_bool(HaveAArch64()) then {
        assert(aarch32, "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:4032.22-4032.23")
    };
    return(aarch32)
}

val HaveRME : unit -> bool

$[complete]
function HaveRME () = {
    return(IsFeatureImplemented(FEAT_RME))
}

val HaveSecureState : unit -> bool

$[complete]
function HaveSecureState () = {
    if not_bool(HaveEL(EL3)) then {
        return(SecureOnlyImplementation())
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveRME(), not_bool(HaveSecureEL2Ext())) then {
        return(false)
    };
    return(true)
}

val EffectiveSCR_EL3_NS : unit -> bitvector(1)

$[complete]
function EffectiveSCR_EL3_NS () = {
    if not_bool(HaveSecureState()) then {
        return(0b1)
    } else if not_bool(HaveEL(EL3)) then {
        return(0b0)
    } else {
        return(_get_SCR_EL3_Type_NS(SCR_EL3))
    }
}

val Unreachable : unit -> unit

$[complete]
function Unreachable () = {
    assert(false, "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:4096.16-4096.17")
}

val SecurityStateAtEL : bitvector(2) -> SecurityState

$[complete]
function SecurityStateAtEL EL = {
    var effective_nse_ns : bits(2) = undefined_bitvector(2);
    if HaveRME() then {
        if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(EL, EL3) then {
            return(SS_Root)
        };
        let effective_nse_ns : bits(2) = $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(_get_SCR_EL3_Type_NSE(SCR_EL3), EffectiveSCR_EL3_NS());
        $[complete] match effective_nse_ns {
          0b00 => {
              if HaveSecureEL2Ext() then {
                  return(SS_Secure)
              } else {
                  Unreachable()
              }
          },
          0b01 => {
              return(SS_NonSecure)
          },
          0b11 => {
              return(SS_Realm)
          },
          _ => {
              Unreachable()
          }
        }
    };
    if not_bool(HaveEL(EL3)) then {
        if SecureOnlyImplementation() then {
            return(SS_Secure)
        } else {
            return(SS_NonSecure)
        }
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(EL, EL3) then {
        return(SS_Secure)
    } else {
        assert($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "!=", "is_infix" = true }] neq_bits(EL, EL2), EL2Enabled()), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:4136.39-4136.40");
        if not_bool(ELUsingAArch32(EL3)) then {
            return(if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_SCR_EL3_Type_NS(SCR_EL3), 0b1) then
              SS_NonSecure
            else
              SS_Secure)
        } else {
            return(if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_SCR_Type_NS(SCR), 0b1) then
              SS_NonSecure
            else
              SS_Secure)
        }
    }
}

val CurrentSecurityState : unit -> SecurityState

$[complete]
function CurrentSecurityState () = {
    return(SecurityStateAtEL(PSTATE.EL))
}

val undefined_EDSCR_Type : unit -> EDSCR_Type

$[complete]
function undefined_EDSCR_Type () = struct EDSCR_Type { bits = undefined_bitvector(32) }

$[fix_location]
val _get_EDSCR_Type_SDD : EDSCR_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_EDSCR_Type_SDD v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 16, 16)

overload _mod_SDD = {_get_EDSCR_Type_SDD}

$[fix_location]
val _get_EDSCR_Type_STATUS : EDSCR_Type -> bitvector(6)

$[complete]
$[fix_location]
function _get_EDSCR_Type_STATUS v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 5, 0)

overload _mod_STATUS = {_get_EDSCR_Type_STATUS}

val undefined_MDCCSR_EL0_Type : unit -> MDCCSR_EL0_Type

$[complete]
function undefined_MDCCSR_EL0_Type () = struct MDCCSR_EL0_Type { bits = undefined_bitvector(64) }

register MDCCSR_EL0 : MDCCSR_EL0_Type

register _EDSCR : EDSCR_Type

val EDSCR_read : unit -> EDSCR_Type

$[complete]
function EDSCR_read () = {
    var r : EDSCR_Type = _EDSCR;
    r.bits[30 .. 29] = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(MDCCSR_EL0.bits, 29, 2);
    return(r)
}

val Halted : unit -> bool

$[complete]
function Halted () = {
    return(not_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_EDSCR_Type_STATUS(EDSCR_read()), 0b000001), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_EDSCR_Type_STATUS(EDSCR_read()), 0b000010))))
}

val ConstrainUnpredictableBool : Unpredictable -> bool

$[complete]
function ConstrainUnpredictableBool which = {
    return(__UNKNOWN_boolean())
}

val ELIsInHost : bitvector(2) -> bool

$[complete]
function ELIsInHost el = {
    if $[overloaded { "name" = "|", "is_infix" = true }] or_bool(not_bool(HaveVirtHostExt()), ELUsingAArch32(EL2)) then {
        return(false)
    };
    $[complete] match el {
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL3) => {
          return(false)
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL2) => {
          return($[overloaded { "name" = "&", "is_infix" = true }] and_bool(EL2Enabled(), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_HCR_EL2_Type_E2H(HCR_EL2), 0b1)))
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL1) => {
          return(false)
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL0) => {
          return($[overloaded { "name" = "&", "is_infix" = true }] and_bool(EL2Enabled(), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(_get_HCR_EL2_Type_E2H(HCR_EL2), _get_HCR_EL2_Type_TGE(HCR_EL2)), 0b11)))
      },
      _ => {
          Unreachable();
          return(undefined_bool() : bool)
      }
    }
}

val HavePACExt : unit -> bool

$[complete]
function HavePACExt () = {
    return(IsFeatureImplemented(FEAT_PAuth))
}

val S1TranslationRegime : bitvector(2) -> bitvector(2)

$[complete]
function S1TranslationRegime el = {
    if $[overloaded { "name" = "!=", "is_infix" = true }] neq_bits(el, EL0) then {
        return(el)
    } else if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveEL(EL3), ELUsingAArch32(EL3)), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_SCR_Type_NS(SCR), 0b0)) then {
        return(EL3)
    } else if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveVirtHostExt(), ELIsInHost(el)) then {
        return(EL2)
    } else {
        return(EL1)
    }
}

val S1TranslationRegime__1 : unit -> bitvector(2)

$[complete]
function S1TranslationRegime__1 () = {
    return(S1TranslationRegime(PSTATE.EL))
}

val undefined_TCR_EL1_Type : unit -> TCR_EL1_Type

$[complete]
function undefined_TCR_EL1_Type () = struct TCR_EL1_Type { bits = undefined_bitvector(64) }

$[fix_location]
val _get_TCR_EL1_Type_TBI0 : TCR_EL1_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_TCR_EL1_Type_TBI0 v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 37, 37)

$[fix_location]
val _get_TCR_EL2_Type_TBI0 : TCR_EL2_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_TCR_EL2_Type_TBI0 v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 37, 37)

overload _mod_TBI0 = {_get_TCR_EL1_Type_TBI0}

overload _mod_TBI0 = {_get_TCR_EL2_Type_TBI0}

$[fix_location]
val _get_TCR_EL1_Type_TBI1 : TCR_EL1_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_TCR_EL1_Type_TBI1 v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 38, 38)

$[fix_location]
val _get_TCR_EL2_Type_TBI1 : TCR_EL2_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_TCR_EL2_Type_TBI1 v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 38, 38)

overload _mod_TBI1 = {_get_TCR_EL1_Type_TBI1}

overload _mod_TBI1 = {_get_TCR_EL2_Type_TBI1}

$[fix_location]
val _get_TCR_EL1_Type_TBID0 : TCR_EL1_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_TCR_EL1_Type_TBID0 v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 51, 51)

$[fix_location]
val _get_TCR_EL2_Type_TBID0 : TCR_EL2_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_TCR_EL2_Type_TBID0 v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 51, 51)

overload _mod_TBID0 = {_get_TCR_EL1_Type_TBID0}

overload _mod_TBID0 = {_get_TCR_EL2_Type_TBID0}

$[fix_location]
val _get_TCR_EL1_Type_TBID1 : TCR_EL1_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_TCR_EL1_Type_TBID1 v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 52, 52)

$[fix_location]
val _get_TCR_EL2_Type_TBID1 : TCR_EL2_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_TCR_EL2_Type_TBID1 v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 52, 52)

overload _mod_TBID1 = {_get_TCR_EL1_Type_TBID1}

overload _mod_TBID1 = {_get_TCR_EL2_Type_TBID1}

register TCR_EL1 : TCR_EL1_Type

val undefined_TCR_EL2_Type : unit -> TCR_EL2_Type

$[complete]
function undefined_TCR_EL2_Type () = struct TCR_EL2_Type { bits = undefined_bitvector(64) }

$[fix_location]
val _get_TCR_EL2_Type_TBI : TCR_EL2_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_TCR_EL2_Type_TBI v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 20, 20)

$[fix_location]
val _get_TCR_EL3_Type_TBI : TCR_EL3_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_TCR_EL3_Type_TBI v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 20, 20)

overload _mod_TBI = {_get_TCR_EL2_Type_TBI}

overload _mod_TBI = {_get_TCR_EL3_Type_TBI}

$[fix_location]
val _get_TCR_EL2_Type_TBID : TCR_EL2_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_TCR_EL2_Type_TBID v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 29, 29)

$[fix_location]
val _get_TCR_EL3_Type_TBID : TCR_EL3_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_TCR_EL3_Type_TBID v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 29, 29)

overload _mod_TBID = {_get_TCR_EL2_Type_TBID}

overload _mod_TBID = {_get_TCR_EL3_Type_TBID}

register TCR_EL2 : TCR_EL2_Type

val undefined_TCR_EL3_Type : unit -> TCR_EL3_Type

$[complete]
function undefined_TCR_EL3_Type () = struct TCR_EL3_Type { bits = undefined_bitvector(64) }

register TCR_EL3 : TCR_EL3_Type

val EffectiveTBI : forall ('IsInstr : Bool).
  (bitvector(64), bool('IsInstr), bitvector(2)) -> bitvector(1)

$[complete]
function EffectiveTBI (address, IsInstr, el) = {
    var tbi : bits(1) = undefined_bitvector(1);
    var tbid : bits(1) = undefined_bitvector(1);
    assert(HaveEL(el), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6080.21-6080.22");
    let regime : bits(2) = S1TranslationRegime(el);
    assert(not_bool(ELUsingAArch32(regime)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6082.43-6082.44");
    $[complete] match regime {
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL1) => {
          tbi = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(address, 55)], 0b1) then
            _get_TCR_EL1_Type_TBI1(TCR_EL1)
          else
            _get_TCR_EL1_Type_TBI0(TCR_EL1);
          if HavePACExt() then {
              tbid = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(address, 55)], 0b1) then
                _get_TCR_EL1_Type_TBID1(TCR_EL1)
              else
                _get_TCR_EL1_Type_TBID0(TCR_EL1)
          };
          ()
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL2) => {
          if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveVirtHostExt(), ELIsInHost(el)) then {
              tbi = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(address, 55)], 0b1) then
                _get_TCR_EL2_Type_TBI1(TCR_EL2)
              else
                _get_TCR_EL2_Type_TBI0(TCR_EL2);
              if HavePACExt() then {
                  tbid = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(address, 55)], 0b1) then
                    _get_TCR_EL2_Type_TBID1(TCR_EL2)
                  else
                    _get_TCR_EL2_Type_TBID0(TCR_EL2)
              };
              ()
          } else {
              tbi = _get_TCR_EL2_Type_TBI(TCR_EL2);
              if HavePACExt() then {
                  tbid = _get_TCR_EL2_Type_TBID(TCR_EL2)
              };
              ()
          }
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL3) => {
          tbi = _get_TCR_EL3_Type_TBI(TCR_EL3);
          if HavePACExt() then {
              tbid = _get_TCR_EL3_Type_TBID(TCR_EL3)
          };
          ()
      },
      _ => ()
    };
    return(if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(tbi, 0b1), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool(not_bool(HavePACExt()), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(tbid, 0b0)), not_bool(IsInstr))) then
      0b1
    else
      0b0)
}

val AddrTop : forall ('IsInstr : Bool).
  (bitvector(64), bool('IsInstr), bitvector(2)) -> int

$[complete]
function AddrTop (address, IsInstr, el) = {
    assert(HaveEL(el), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6128.21-6128.22");
    let regime : bits(2) = S1TranslationRegime(el);
    if ELUsingAArch32(regime) then {
        return(31)
    } else {
        if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(EffectiveTBI(address, IsInstr, el), 0b1) then {
            return(55)
        } else {
            return(63)
        }
    }
}

val IsInHost : unit -> bool

$[complete]
function IsInHost () = {
    return(ELIsInHost(PSTATE.EL))
}

val AArch64_BranchAddr : (bitvector(64), bitvector(2)) -> bitvector(64)

$[complete]
function AArch64_BranchAddr (vaddress, el) = {
    assert(not_bool(UsingAArch32()), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6150.35-6150.36");
    let 'msbit = AddrTop(vaddress, true, el);
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_int(msbit, 63) then {
        return(vaddress)
    } else {
        assert(and_bool(lteq_int(0, $[overloaded { "name" = "__size", "is_infix" = false }] __id(msbit)), lt_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(msbit), 64)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6155.54-6155.55");
        if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL0), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL1)), IsInHost()), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(vaddress, msbit)], 0b1)) then {
            return($[overloaded { "name" = "SignExtend", "is_infix" = false }] SignExtend0($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(vaddress, msbit, 0), 64))
        } else {
            return($[overloaded { "name" = "ZeroExtend", "is_infix" = false }] ZeroExtend0($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(vaddress, msbit, 0), 64))
        }
    }
}

val HaveTME : unit -> bool

$[complete]
function HaveTME () = {
    return(IsFeatureImplemented(FEAT_TME))
}

val BadMode : bitvector(5) -> bool

$[complete]
function BadMode mode = {
    var valid_name : bool = undefined_bool();
    $[complete] match mode {
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, M32_Monitor) => {
          valid_name = HaveAArch32EL(EL3)
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, M32_Hyp) => {
          valid_name = HaveAArch32EL(EL2)
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, M32_FIQ) => {
          valid_name = HaveAArch32EL(EL1)
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, M32_IRQ) => {
          valid_name = HaveAArch32EL(EL1)
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, M32_Svc) => {
          valid_name = HaveAArch32EL(EL1)
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, M32_Abort) => {
          valid_name = HaveAArch32EL(EL1)
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, M32_Undef) => {
          valid_name = HaveAArch32EL(EL1)
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, M32_System) => {
          valid_name = HaveAArch32EL(EL1)
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, M32_User) => {
          valid_name = HaveAArch32EL(EL0)
      },
      _ => {
          valid_name = false
      }
    };
    let valid_name = valid_name;
    return(not_bool(valid_name))
}

val PC_read : unit -> bitvector(64)

$[complete]
function PC_read () = {
    return(_PC)
}

val BRBEBranch : forall ('cond : Bool).
  (BranchType, bool('cond), bitvector(64)) -> unit

$[complete]
$[spliced]
function BRBEBranch (br_type, cond, target_address) = throw(Error_ImplementationDefined("bridge-cut BRBEBranch"))

val HaveBRBExt : unit -> bool

$[complete]
function HaveBRBExt () = {
    return(IsFeatureImplemented(FEAT_BRBE))
}

val HaveStatisticalProfiling : unit -> bool

$[complete]
function HaveStatisticalProfiling () = {
    return(IsFeatureImplemented(FEAT_SPE))
}

val SPEBranch : forall ('N : Int) ('conditional : Bool) ('taken_flag : Bool), 'N >= 0.
  (bitvector('N), BranchType, bool('conditional), bool('taken_flag)) -> unit

$[complete]
$[spliced]
function SPEBranch (target, branch_type, conditional, taken_flag) = throw(Error_ImplementationDefined("bridge-cut SPEBranch"))

val Hint_Branch : BranchType -> unit

$[complete]
function Hint_Branch hint = {
    Branchtypetaken = hint;
    return()
}

val BranchTo : forall ('N : Int) ('branch_conditional : Bool), 'N >= 0.
  (bitvector('N), BranchType, bool('branch_conditional)) -> unit

$[complete]
function BranchTo (target, branch_type, branch_conditional) = {
    Hint_Branch(branch_type);
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] bitvector_length(target), 32) then {
        assert(UsingAArch32(), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6804.29-6804.30");
        _PC = $[overloaded { "name" = "ZeroExtend", "is_infix" = false }] ZeroExtend0(target, 64)
    } else {
        assert($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] bitvector_length(target), 64), not_bool(UsingAArch32())), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6807.50-6807.51");
        let target_vaddress : bits(64) = AArch64_BranchAddr($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(target, 63, 0), PSTATE.EL);
        if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveBRBExt(), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(branch_type, BranchType_DIR), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(branch_type, BranchType_INDIR), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(branch_type, BranchType_DIRCALL), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(branch_type, BranchType_INDCALL), $[overloaded { "name" = "==", "is_infix" = true }] eq_any(branch_type, BranchType_RET)))))) then {
            BRBEBranch(branch_type, branch_conditional, target_vaddress)
        };
        let branch_taken : bool = true;
        if HaveStatisticalProfiling() then {
            SPEBranch(target, branch_type, branch_conditional, branch_taken)
        };
        sail_branch_announce(64, target_vaddress);
        _PC = target_vaddress
    };
    __BranchTaken = true;
    return()
}

val FloorPow2 : forall ('x : Int). int('x) -> nat

$[complete]
function FloorPow2 x = {
    assert($[overloaded { "name" = ">=", "is_infix" = true }] gteq_int(x, 0), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6832.17-6832.18");
    var n : {('n : Int), 'n > 0. int('n)} = 1;
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_int(x, 0) then {
        return(0)
    };
    while $[overloaded { "name" = ">=", "is_infix" = true }] gteq_int(x, 2 ^ n) do {
        n = $[overloaded { "name" = "+", "is_infix" = true }] add_atom(n, 1)
    };
    let 'n = n;
    let r = 2 ^ ($[overloaded { "name" = "-", "is_infix" = true }] sub_atom(n, 1));
    assert($[overloaded { "name" = ">=", "is_infix" = true }] gteq_int(r, 0), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6842.17-6842.18");
    return(r)
}

val CeilPow2 : forall ('x : Int). int('x) -> nat

$[complete]
function CeilPow2 x = {
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_int(x, 0) then {
        return(0)
    };
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_int(x, 1) then {
        return(2)
    };
    return($[overloaded { "name" = "*", "is_infix" = true }] mult_atom(FloorPow2($[overloaded { "name" = "-", "is_infix" = true }] sub_atom(x, 1)), 2))
}

val IsPow2 : forall ('x : Int). int('x) -> bool

$[complete]
function IsPow2 x = {
    if $[overloaded { "name" = "<=", "is_infix" = true }] lteq_int(x, 0) then {
        return(false)
    };
    return($[overloaded { "name" = "==", "is_infix" = true }] eq_int(FloorPow2(x), CeilPow2(x)))
}

val MaxImplementedVL : unit -> int

$[complete]
function MaxImplementedVL () = MAX_VL

val ImplementedSVEVectorLength : int -> {128, 256, 512, 1024, 2048}

$[complete]
function ImplementedSVEVectorLength nbits_in = {
    let 'maxbits = MaxImplementedVL();
    assert($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "<=", "is_infix" = true }] lteq_int(128, maxbits), $[overloaded { "name" = "<=", "is_infix" = true }] lteq_int(maxbits, 2048)), IsPow2(maxbits)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6873.63-6873.64");
    var nbits : int = $[overloaded { "name" = "Min", "is_infix" = false }] min_int(nbits_in, maxbits);
    assert($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "<=", "is_infix" = true }] lteq_int(128, nbits), $[overloaded { "name" = "<=", "is_infix" = true }] lteq_int(nbits, 2048)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "Align", "is_infix" = false }] Align_int(nbits, 128), nbits)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6875.70-6875.71");
    while $[overloaded { "name" = ">", "is_infix" = true }] gt_int(nbits, 128) do {
        if IsPow2(nbits) then {
            let 'nbits = nbits;
            assert(or_bool(or_bool(or_bool(or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(nbits), 128), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(nbits), 256)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(nbits), 512)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(nbits), 1024)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(nbits), 2048)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6879.44-6879.45");
            return(nbits)
        };
        nbits = $[overloaded { "name" = "-", "is_infix" = true }] sub_atom(nbits, 128)
    };
    let 'nbits = nbits;
    assert(or_bool(or_bool(or_bool(or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(nbits), 128), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(nbits), 256)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(nbits), 512)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(nbits), 1024)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(nbits), 2048)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6885.36-6885.37");
    return(nbits)
}

val undefined_ZCR_EL1_Type : unit -> ZCR_EL1_Type

$[complete]
function undefined_ZCR_EL1_Type () = struct ZCR_EL1_Type { bits = undefined_bitvector(64) }

$[fix_location]
val _get_ZCR_EL1_Type_LEN : ZCR_EL1_Type -> bitvector(4)

$[complete]
$[fix_location]
function _get_ZCR_EL1_Type_LEN v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 3, 0)

$[fix_location]
val _get_SMCR_EL1_Type_LEN : SMCR_EL1_Type -> bitvector(4)

$[complete]
$[fix_location]
function _get_SMCR_EL1_Type_LEN v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 3, 0)

$[fix_location]
val _get_SMCR_EL2_Type_LEN : SMCR_EL2_Type -> bitvector(4)

$[complete]
$[fix_location]
function _get_SMCR_EL2_Type_LEN v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 3, 0)

$[fix_location]
val _get_SMCR_EL3_Type_LEN : SMCR_EL3_Type -> bitvector(4)

$[complete]
$[fix_location]
function _get_SMCR_EL3_Type_LEN v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 3, 0)

$[fix_location]
val _get_ZCR_EL2_Type_LEN : ZCR_EL2_Type -> bitvector(4)

$[complete]
$[fix_location]
function _get_ZCR_EL2_Type_LEN v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 3, 0)

$[fix_location]
val _get_ZCR_EL3_Type_LEN : ZCR_EL3_Type -> bitvector(4)

$[complete]
$[fix_location]
function _get_ZCR_EL3_Type_LEN v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 3, 0)

overload _mod_LEN = {_get_ZCR_EL1_Type_LEN}

overload _mod_LEN = {_get_ZCR_EL2_Type_LEN}

overload _mod_LEN = {_get_ZCR_EL3_Type_LEN}

overload _mod_LEN = {_get_SMCR_EL1_Type_LEN}

overload _mod_LEN = {_get_SMCR_EL2_Type_LEN}

overload _mod_LEN = {_get_SMCR_EL3_Type_LEN}

register ZCR_EL1 : ZCR_EL1_Type

val undefined_ZCR_EL2_Type : unit -> ZCR_EL2_Type

$[complete]
function undefined_ZCR_EL2_Type () = struct ZCR_EL2_Type { bits = undefined_bitvector(64) }

register ZCR_EL2 : ZCR_EL2_Type

val undefined_ZCR_EL3_Type : unit -> ZCR_EL3_Type

$[complete]
function undefined_ZCR_EL3_Type () = struct ZCR_EL3_Type { bits = undefined_bitvector(64) }

register ZCR_EL3 : ZCR_EL3_Type

val CurrentNSVL_read : unit -> {128, 256, 512, 1024, 2048}

$[complete]
function CurrentNSVL_read () = {
    var vl : int = undefined_int();
    if $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL1), $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL0), not_bool(IsInHost()))) then {
        vl = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(_get_ZCR_EL1_Type_LEN(ZCR_EL1))
    };
    if $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL2), $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL0), IsInHost())) then {
        vl = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(_get_ZCR_EL2_Type_LEN(ZCR_EL2))
    } else if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL0), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL1)), EL2Enabled()) then {
        vl = $[overloaded { "name" = "Min", "is_infix" = false }] min_int(vl, $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(_get_ZCR_EL2_Type_LEN(ZCR_EL2)))
    } else ();
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL3) then {
        vl = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(_get_ZCR_EL3_Type_LEN(ZCR_EL3))
    } else if HaveEL(EL3) then {
        vl = $[overloaded { "name" = "Min", "is_infix" = false }] min_int(vl, $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(_get_ZCR_EL3_Type_LEN(ZCR_EL3)))
    } else ();
    vl : int = $[overloaded { "name" = "*", "is_infix" = true }] mult_atom($[overloaded { "name" = "+", "is_infix" = true }] add_atom(vl, 1), 128);
    let 'vl = ImplementedSVEVectorLength(vl);
    return(vl)
}

val MaxImplementedSVL : unit -> int

$[complete]
function MaxImplementedSVL () = __max_implemented_smeveclen

val SupportedPowerTwoSVL : forall ('nbits : Int). int('nbits) -> bool

$[complete]
function SupportedPowerTwoSVL nbits = {
    true
}

val ImplementedSMEVectorLength : forall ('nbits_in : Int).
  int('nbits_in) -> {128, 256, 512, 1024, 2048}

$[complete]
function ImplementedSMEVectorLength nbits_in = {
    let 'maxbits = MaxImplementedSVL();
    assert(or_bool(or_bool(or_bool(or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(maxbits), 128), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(maxbits), 256)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(maxbits), 512)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(maxbits), 1024)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(maxbits), 2048)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6932.38-6932.39");
    var nbits : int = $[overloaded { "name" = "Min", "is_infix" = false }] min_int(nbits_in, maxbits);
    assert($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "<=", "is_infix" = true }] lteq_int(128, nbits), $[overloaded { "name" = "<=", "is_infix" = true }] lteq_int(nbits, 2048)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "Align", "is_infix" = false }] Align_int(nbits, 128), nbits)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6934.70-6934.71");
    while $[overloaded { "name" = ">", "is_infix" = true }] gt_int(nbits, 128) do {
        if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(IsPow2(nbits), SupportedPowerTwoSVL(nbits)) then {
            let 'nbits = nbits;
            assert(or_bool(or_bool(or_bool(or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(nbits), 128), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(nbits), 256)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(nbits), 512)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(nbits), 1024)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(nbits), 2048)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6938.44-6938.45");
            return(nbits)
        };
        nbits = $[overloaded { "name" = "-", "is_infix" = true }] sub_atom(nbits, 128)
    };
    nbits : int = 128;
    while $[overloaded { "name" = "<", "is_infix" = true }] lt_int(nbits, maxbits) do {
        if SupportedPowerTwoSVL(nbits) then {
            let 'nbits = nbits;
            assert(or_bool(or_bool(or_bool(or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(nbits), 128), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(nbits), 256)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(nbits), 512)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(nbits), 1024)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(nbits), 2048)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6947.44-6947.45");
            return(nbits)
        };
        nbits = $[overloaded { "name" = "*", "is_infix" = true }] mult_atom(nbits, 2)
    };
    return(maxbits)
}

val undefined_SMCR_EL1_Type : unit -> SMCR_EL1_Type

$[complete]
function undefined_SMCR_EL1_Type () = struct SMCR_EL1_Type { bits = undefined_bitvector(64) }

$[fix_location]
val _get_SMCR_EL1_Type_FA64 : SMCR_EL1_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_SMCR_EL1_Type_FA64 v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 31, 31)

$[fix_location]
val _get_SMCR_EL2_Type_FA64 : SMCR_EL2_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_SMCR_EL2_Type_FA64 v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 31, 31)

$[fix_location]
val _get_SMCR_EL3_Type_FA64 : SMCR_EL3_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_SMCR_EL3_Type_FA64 v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 31, 31)

overload _mod_FA64 = {_get_SMCR_EL1_Type_FA64}

overload _mod_FA64 = {_get_SMCR_EL2_Type_FA64}

overload _mod_FA64 = {_get_SMCR_EL3_Type_FA64}

register SMCR_EL1 : SMCR_EL1_Type

val undefined_SMCR_EL2_Type : unit -> SMCR_EL2_Type

$[complete]
function undefined_SMCR_EL2_Type () = struct SMCR_EL2_Type { bits = undefined_bitvector(64) }

register SMCR_EL2 : SMCR_EL2_Type

val undefined_SMCR_EL3_Type : unit -> SMCR_EL3_Type

$[complete]
function undefined_SMCR_EL3_Type () = struct SMCR_EL3_Type { bits = undefined_bitvector(64) }

register SMCR_EL3 : SMCR_EL3_Type

val CurrentSVL_read : unit -> {128, 256, 512, 1024, 2048}

$[complete]
function CurrentSVL_read () = {
    var vl : int = undefined_int();
    if $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL1), $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL0), not_bool(IsInHost()))) then {
        vl = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(_get_SMCR_EL1_Type_LEN(SMCR_EL1))
    };
    if $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL2), $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL0), IsInHost())) then {
        vl = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(_get_SMCR_EL2_Type_LEN(SMCR_EL2))
    } else if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL0), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL1)), EL2Enabled()) then {
        vl = $[overloaded { "name" = "Min", "is_infix" = false }] min_int(vl, $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(_get_SMCR_EL2_Type_LEN(SMCR_EL2)))
    } else ();
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL3) then {
        vl = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(_get_SMCR_EL3_Type_LEN(SMCR_EL3))
    } else if HaveEL(EL3) then {
        vl = $[overloaded { "name" = "Min", "is_infix" = false }] min_int(vl, $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(_get_SMCR_EL3_Type_LEN(SMCR_EL3)))
    } else ();
    vl : int = $[overloaded { "name" = "*", "is_infix" = true }] mult_atom($[overloaded { "name" = "+", "is_infix" = true }] add_atom(vl, 1), 128);
    let 'vl = ImplementedSMEVectorLength(vl);
    return(vl)
}

val HaveSME : unit -> bool

$[complete]
function HaveSME () = {
    return(IsFeatureImplemented(FEAT_SME))
}

val CurrentVL_read : unit -> {128, 256, 512, 1024, 2048}

$[complete]
function CurrentVL_read () = {
    let 'SVL = CurrentSVL_read();
    return(if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveSME(), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.SM, 0b1)) then
      SVL
    else
      CurrentNSVL_read())
}

val undefined_GCSPR_EL0_Type : unit -> GCSPR_EL0_Type

$[complete]
function undefined_GCSPR_EL0_Type () = struct GCSPR_EL0_Type { bits = undefined_bitvector(64) }

$[fix_location]
val _get_GCSPR_EL0_Type_PTR : GCSPR_EL0_Type -> bitvector(61)

$[complete]
$[fix_location]
function _get_GCSPR_EL0_Type_PTR v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 63, 3)

$[fix_location]
val _get_GCSPR_EL1_Type_PTR : GCSPR_EL1_Type -> bitvector(61)

$[complete]
$[fix_location]
function _get_GCSPR_EL1_Type_PTR v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 63, 3)

$[fix_location]
val _get_GCSPR_EL2_Type_PTR : GCSPR_EL2_Type -> bitvector(61)

$[complete]
$[fix_location]
function _get_GCSPR_EL2_Type_PTR v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 63, 3)

$[fix_location]
val _get_GCSPR_EL3_Type_PTR : GCSPR_EL3_Type -> bitvector(61)

$[complete]
$[fix_location]
function _get_GCSPR_EL3_Type_PTR v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 63, 3)

overload _mod_PTR = {_get_GCSPR_EL0_Type_PTR}

overload _mod_PTR = {_get_GCSPR_EL1_Type_PTR}

overload _mod_PTR = {_get_GCSPR_EL2_Type_PTR}

overload _mod_PTR = {_get_GCSPR_EL3_Type_PTR}

register GCSPR_EL0 : GCSPR_EL0_Type

val undefined_GCSPR_EL1_Type : unit -> GCSPR_EL1_Type

$[complete]
function undefined_GCSPR_EL1_Type () = struct GCSPR_EL1_Type { bits = undefined_bitvector(64) }

register GCSPR_EL1 : GCSPR_EL1_Type

val undefined_GCSPR_EL2_Type : unit -> GCSPR_EL2_Type

$[complete]
function undefined_GCSPR_EL2_Type () = struct GCSPR_EL2_Type { bits = undefined_bitvector(64) }

register GCSPR_EL2 : GCSPR_EL2_Type

val undefined_GCSPR_EL3_Type : unit -> GCSPR_EL3_Type

$[complete]
function undefined_GCSPR_EL3_Type () = struct GCSPR_EL3_Type { bits = undefined_bitvector(64) }

register GCSPR_EL3 : GCSPR_EL3_Type

val HaveGCS : unit -> bool

$[complete]
function HaveGCS () = {
    return(IsFeatureImplemented(FEAT_GCS))
}

val undefined_CPACR_EL1_Type : unit -> CPACR_EL1_Type

$[complete]
function undefined_CPACR_EL1_Type () = struct CPACR_EL1_Type { bits = undefined_bitvector(64) }

$[fix_location]
val _get_CPACR_EL1_Type_FPEN : CPACR_EL1_Type -> bitvector(2)

$[complete]
$[fix_location]
function _get_CPACR_EL1_Type_FPEN v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 21, 20)

$[fix_location]
val _get_CPTR_EL2_Type_FPEN : CPTR_EL2_Type -> bitvector(2)

$[complete]
$[fix_location]
function _get_CPTR_EL2_Type_FPEN v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 21, 20)

overload _mod_FPEN = {_get_CPACR_EL1_Type_FPEN}

overload _mod_FPEN = {_get_CPTR_EL2_Type_FPEN}

$[fix_location]
val _get_CPACR_EL1_Type_SMEN : CPACR_EL1_Type -> bitvector(2)

$[complete]
$[fix_location]
function _get_CPACR_EL1_Type_SMEN v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 25, 24)

$[fix_location]
val _get_CPTR_EL2_Type_SMEN : CPTR_EL2_Type -> bitvector(2)

$[complete]
$[fix_location]
function _get_CPTR_EL2_Type_SMEN v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 25, 24)

overload _mod_SMEN = {_get_CPACR_EL1_Type_SMEN}

overload _mod_SMEN = {_get_CPTR_EL2_Type_SMEN}

$[fix_location]
val _get_CPACR_EL1_Type_ZEN : CPACR_EL1_Type -> bitvector(2)

$[complete]
$[fix_location]
function _get_CPACR_EL1_Type_ZEN v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 17, 16)

$[fix_location]
val _get_CPTR_EL2_Type_ZEN : CPTR_EL2_Type -> bitvector(2)

$[complete]
$[fix_location]
function _get_CPTR_EL2_Type_ZEN v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 17, 16)

overload _mod_ZEN = {_get_CPACR_EL1_Type_ZEN}

overload _mod_ZEN = {_get_CPTR_EL2_Type_ZEN}

register CPACR_EL1 : CPACR_EL1_Type

val undefined_CPTR_EL2_Type : unit -> CPTR_EL2_Type

$[complete]
function undefined_CPTR_EL2_Type () = struct CPTR_EL2_Type { bits = undefined_bitvector(64) }

$[fix_location]
val _get_CPTR_EL2_Type_TFP : CPTR_EL2_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_CPTR_EL2_Type_TFP v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 10, 10)

$[fix_location]
val _get_CPTR_EL3_Type_TFP : CPTR_EL3_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_CPTR_EL3_Type_TFP v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 10, 10)

overload _mod_TFP = {_get_CPTR_EL2_Type_TFP}

overload _mod_TFP = {_get_CPTR_EL3_Type_TFP}

$[fix_location]
val _get_CPTR_EL2_Type_TSM : CPTR_EL2_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_CPTR_EL2_Type_TSM v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 12, 12)

overload _mod_TSM = {_get_CPTR_EL2_Type_TSM}

$[fix_location]
val _get_CPTR_EL2_Type_TZ : CPTR_EL2_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_CPTR_EL2_Type_TZ v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 8, 8)

overload _mod_TZ = {_get_CPTR_EL2_Type_TZ}

register CPTR_EL2 : CPTR_EL2_Type

val undefined_CPTR_EL3_Type : unit -> CPTR_EL3_Type

$[complete]
function undefined_CPTR_EL3_Type () = struct CPTR_EL3_Type { bits = undefined_bitvector(64) }

$[fix_location]
val _get_CPTR_EL3_Type_ESM : CPTR_EL3_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_CPTR_EL3_Type_ESM v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 12, 12)

overload _mod_ESM = {_get_CPTR_EL3_Type_ESM}

$[fix_location]
val _get_CPTR_EL3_Type_EZ : CPTR_EL3_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_CPTR_EL3_Type_EZ v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 8, 8)

overload _mod_EZ = {_get_CPTR_EL3_Type_EZ}

register CPTR_EL3 : CPTR_EL3_Type

val HaveSVE : unit -> bool

$[complete]
function HaveSVE () = {
    return(IsFeatureImplemented(FEAT_SVE))
}

val IsOriginalSVEEnabled : bitvector(2) -> bool

$[complete]
function IsOriginalSVEEnabled el = {
    var disabled : bool = undefined_bool();
    if ELUsingAArch32(el) then {
        return(false)
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL0), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL1)), not_bool(IsInHost())) then {
        $[complete] match _get_CPACR_EL1_Type_ZEN(CPACR_EL1) {
          [_, 0b0] => {
              disabled = true
          },
          0b01 => {
              disabled = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL0)
          },
          _ : bitvector(2) => {
              disabled = false
          }
        };
        if disabled then {
            return(false)
        };
        ()
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL0), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL1), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL2))), EL2Enabled()) then {
        if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveVirtHostExt(), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_HCR_EL2_Type_E2H(HCR_EL2), 0b1)) then {
            $[complete] match _get_CPTR_EL2_Type_ZEN(CPTR_EL2) {
              [_, 0b0] => {
                  disabled = true
              },
              0b01 => {
                  disabled = $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL0), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_HCR_EL2_Type_TGE(HCR_EL2), 0b1))
              },
              _ : bitvector(2) => {
                  disabled = false
              }
            };
            if disabled then {
                return(false)
            };
            ()
        } else {
            if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_CPTR_EL2_Type_TZ(CPTR_EL2), 0b1) then {
                return(false)
            };
            ()
        }
    };
    if HaveEL(EL3) then {
        if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_CPTR_EL3_Type_EZ(CPTR_EL3), 0b0) then {
            return(false)
        };
        ()
    };
    return(true)
}

val IsSMEEnabled : bitvector(2) -> bool

$[complete]
function IsSMEEnabled el = {
    var disabled : bool = undefined_bool();
    if ELUsingAArch32(el) then {
        return(false)
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL0), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL1)), not_bool(IsInHost())) then {
        $[complete] match _get_CPACR_EL1_Type_SMEN(CPACR_EL1) {
          [_, 0b0] => {
              disabled = true
          },
          0b01 => {
              disabled = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL0)
          },
          _ : bitvector(2) => {
              disabled = false
          }
        };
        if disabled then {
            return(false)
        };
        ()
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL0), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL1), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL2))), EL2Enabled()) then {
        if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveVirtHostExt(), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_HCR_EL2_Type_E2H(HCR_EL2), 0b1)) then {
            $[complete] match _get_CPTR_EL2_Type_SMEN(CPTR_EL2) {
              [_, 0b0] => {
                  disabled = true
              },
              0b01 => {
                  disabled = $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL0), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_HCR_EL2_Type_TGE(HCR_EL2), 0b1))
              },
              _ : bitvector(2) => {
                  disabled = false
              }
            };
            if disabled then {
                return(false)
            };
            ()
        } else {
            if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_CPTR_EL2_Type_TSM(CPTR_EL2), 0b1) then {
                return(false)
            };
            ()
        }
    };
    if HaveEL(EL3) then {
        if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_CPTR_EL3_Type_ESM(CPTR_EL3), 0b0) then {
            return(false)
        };
        ()
    };
    return(true)
}

val IsSVEEnabled : bitvector(2) -> bool

$[complete]
function IsSVEEnabled el = {
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveSME(), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.SM, 0b1)) then {
        return(IsSMEEnabled(el))
    } else if HaveSVE() then {
        return(IsOriginalSVEEnabled(el))
    } else {
        return(false)
    }
}

type SP_EL0_Type = bits(64)

register SP_EL0 : SP_EL0_Type

type SP_EL1_Type = bits(64)

register SP_EL1 : SP_EL1_Type

type SP_EL2_Type = bits(64)

register SP_EL2 : SP_EL2_Type

type SP_EL3_Type = bits(64)

register SP_EL3 : SP_EL3_Type

val SP_set : bitvector(64) -> unit

$[complete]
function SP_set value_name = {
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.SP, 0b0) then {
        SP_EL0 = value_name
    } else {
        $[complete] match PSTATE.EL {
          ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL0) => {
              SP_EL0 = value_name
          },
          ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL1) => {
              SP_EL1 = value_name
          },
          ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL2) => {
              SP_EL2 = value_name
          },
          ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL3) => {
              SP_EL3 = value_name
          },
          _ => ()
        }
    };
    return()
}

val V_set : forall ('n : Int) ('width : Int), 'width in {8, 16, 32, 64, 128}.
  (int('n), int('width), bitvector('width)) -> unit

$[complete]
function V_set (n, width, value_name) = {
    let 'VL = CurrentVL_read();
    assert($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = ">=", "is_infix" = true }] gteq_int(n, 0), $[overloaded { "name" = "<=", "is_infix" = true }] lteq_int(n, 31)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:7420.27-7420.28");
    assert($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(width, 8), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(width, 16), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(width, 32), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(width, 64), $[overloaded { "name" = "==", "is_infix" = true }] eq_int(width, 128))))), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:7421.78-7421.79");
    let 'vlen = if IsSVEEnabled(PSTATE.EL) then VL else 128;
    if ConstrainUnpredictableBool(Unpredictable_SVEZEROUPPER) then {
        _Z[n] = $[overloaded { "name" = "ZeroExtend", "is_infix" = false }] ZeroExtend0(value_name, MAX_VL)
    } else {
        _Z[n][$[overloaded { "name" = "-", "is_infix" = true }] sub_atom(vlen, 1) .. 0] = $[overloaded { "name" = "ZeroExtend", "is_infix" = false }] ZeroExtend0(value_name, vlen)
    }
}

val X_set : forall ('n : Int) ('width : Int), 'width in {32, 64}.
  (int('n), int('width), bitvector('width)) -> unit

$[complete]
function X_set (n, width, value_name) = {
    assert($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = ">=", "is_infix" = true }] gteq_int(n, 0), $[overloaded { "name" = "<=", "is_infix" = true }] lteq_int(n, 31)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:7435.27-7435.28");
    assert($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(width, 32), $[overloaded { "name" = "==", "is_infix" = true }] eq_int(width, 64)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:7436.36-7436.37");
    if $[overloaded { "name" = "!=", "is_infix" = true }] neq_int(n, 31) then {
        $[overloaded { "name" = "_R", "is_infix" = false }] $[setter] set_R(n, $[overloaded { "name" = "ZeroExtend", "is_infix" = false }] ZeroExtend0(value_name, 64))
    };
    return()
}

val FailTransaction : forall ('retry : Bool). (TMFailure, bool('retry)) -> unit

$[complete]
$[spliced]
function FailTransaction (cause, retry) = throw(Error_ImplementationDefined("bridge-cut FailTransaction"))

val ProcessorID : unit -> int

$[complete]
function ProcessorID () = 0

register __GIC_Active : option(InterruptID) = None()

register __GIC_Pending : option(InterruptID) = None()

val IsAligned__1 : forall ('N : Int) ('y : Int), 'N >= 0.
  (bitvector('N), int('y)) -> bool

$[complete]
function IsAligned__1 (x, y) = {
    return($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(x, $[overloaded { "name" = "Align", "is_infix" = false }] Align_bits(x, y)))
}

val EffectiveSCR_EL3_NSE : unit -> bitvector(1)

$[complete]
function EffectiveSCR_EL3_NSE () = {
    return(if not_bool(HaveRME()) then 0b0 else _get_SCR_EL3_Type_NSE(SCR_EL3))
}

val ELFromM32 : bitvector(5) -> (bool, bitvector(2))

$[complete]
function ELFromM32 mode = {
    var el : bits(2) = undefined_bitvector(2);
    var valid_name : bool = not_bool(BadMode(mode));
    let effective_nse_ns : bits(2) = $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(EffectiveSCR_EL3_NSE(), EffectiveSCR_EL3_NS());
    $[complete] match mode {
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, M32_Monitor) => {
          el = EL3
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, M32_Hyp) => {
          el = EL2
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, M32_FIQ) => {
          el = if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveEL(EL3), not_bool(HaveAArch64())), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_SCR_Type_NS(SCR), 0b0)) then
            EL3
          else
            EL1
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, M32_IRQ) => {
          el = if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveEL(EL3), not_bool(HaveAArch64())), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_SCR_Type_NS(SCR), 0b0)) then
            EL3
          else
            EL1
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, M32_Svc) => {
          el = if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveEL(EL3), not_bool(HaveAArch64())), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_SCR_Type_NS(SCR), 0b0)) then
            EL3
          else
            EL1
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, M32_Abort) => {
          el = if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveEL(EL3), not_bool(HaveAArch64())), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_SCR_Type_NS(SCR), 0b0)) then
            EL3
          else
            EL1
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, M32_Undef) => {
          el = if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveEL(EL3), not_bool(HaveAArch64())), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_SCR_Type_NS(SCR), 0b0)) then
            EL3
          else
            EL1
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, M32_System) => {
          el = if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveEL(EL3), not_bool(HaveAArch64())), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_SCR_Type_NS(SCR), 0b0)) then
            EL3
          else
            EL1
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, M32_User) => {
          el = EL0
      },
      _ => {
          valid_name = false
      }
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool(valid_name, $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL2)), HaveEL(EL3)), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_SCRType_NS(SCR_GEN_read()), 0b0)) then {
        valid_name = false
    } else if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool(valid_name, HaveRME()), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(effective_nse_ns, 0b10)) then {
        valid_name = false
    } else ();
    if not_bool(valid_name) then {
        el = __UNKNOWN_bits(2)
    };
    let el = el;
    return((valid_name, el))
}

val undefined_GCSCR_EL1_Type : unit -> GCSCR_EL1_Type

$[complete]
function undefined_GCSCR_EL1_Type () = struct GCSCR_EL1_Type { bits = undefined_bitvector(64) }

$[fix_location]
val _get_GCSCR_EL1_Type_PCRSEL : GCSCR_EL1_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_GCSCR_EL1_Type_PCRSEL v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 0, 0)

$[fix_location]
val _get_GCSCRE0_EL1_Type_PCRSEL : GCSCRE0_EL1_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_GCSCRE0_EL1_Type_PCRSEL v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 0, 0)

$[fix_location]
val _get_GCSCR_EL2_Type_PCRSEL : GCSCR_EL2_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_GCSCR_EL2_Type_PCRSEL v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 0, 0)

$[fix_location]
val _get_GCSCR_EL3_Type_PCRSEL : GCSCR_EL3_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_GCSCR_EL3_Type_PCRSEL v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 0, 0)

overload _mod_PCRSEL = {_get_GCSCR_EL1_Type_PCRSEL}

overload _mod_PCRSEL = {_get_GCSCR_EL2_Type_PCRSEL}

overload _mod_PCRSEL = {_get_GCSCR_EL3_Type_PCRSEL}

overload _mod_PCRSEL = {_get_GCSCRE0_EL1_Type_PCRSEL}

$[fix_location]
val _get_GCSCR_EL1_Type_RVCHKEN : GCSCR_EL1_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_GCSCR_EL1_Type_RVCHKEN v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 5, 5)

$[fix_location]
val _get_GCSCRE0_EL1_Type_RVCHKEN : GCSCRE0_EL1_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_GCSCRE0_EL1_Type_RVCHKEN v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 5, 5)

$[fix_location]
val _get_GCSCR_EL2_Type_RVCHKEN : GCSCR_EL2_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_GCSCR_EL2_Type_RVCHKEN v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 5, 5)

$[fix_location]
val _get_GCSCR_EL3_Type_RVCHKEN : GCSCR_EL3_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_GCSCR_EL3_Type_RVCHKEN v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 5, 5)

overload _mod_RVCHKEN = {_get_GCSCR_EL1_Type_RVCHKEN}

overload _mod_RVCHKEN = {_get_GCSCR_EL2_Type_RVCHKEN}

overload _mod_RVCHKEN = {_get_GCSCR_EL3_Type_RVCHKEN}

overload _mod_RVCHKEN = {_get_GCSCRE0_EL1_Type_RVCHKEN}

register GCSCR_EL1 : GCSCR_EL1_Type

val undefined_GCSCR_EL2_Type : unit -> GCSCR_EL2_Type

$[complete]
function undefined_GCSCR_EL2_Type () = struct GCSCR_EL2_Type { bits = undefined_bitvector(64) }

register GCSCR_EL2 : GCSCR_EL2_Type

val undefined_GCSCR_EL3_Type : unit -> GCSCR_EL3_Type

$[complete]
function undefined_GCSCR_EL3_Type () = struct GCSCR_EL3_Type { bits = undefined_bitvector(64) }

register GCSCR_EL3 : GCSCR_EL3_Type

val undefined_HSCTLR_Type : unit -> HSCTLR_Type

$[complete]
function undefined_HSCTLR_Type () = struct HSCTLR_Type { bits = undefined_bitvector(32) }

val undefined_SCTLR_EL2_Type : unit -> SCTLR_EL2_Type

$[complete]
function undefined_SCTLR_EL2_Type () = struct SCTLR_EL2_Type { bits = undefined_bitvector(64) }

register SCTLR_EL2 : SCTLR_EL2_Type

register _HSCTLR : HSCTLR_Type

val HSCTLR_read : unit -> HSCTLR_Type

$[complete]
function HSCTLR_read () = {
    var r : HSCTLR_Type = _HSCTLR;
    r.bits[31 .. 0] = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(SCTLR_EL2.bits, 0, 32);
    return(r)
}

val undefined_SCTLR_EL1_Type : unit -> SCTLR_EL1_Type

$[complete]
function undefined_SCTLR_EL1_Type () = struct SCTLR_EL1_Type { bits = undefined_bitvector(64) }

register SCTLR_EL1 : SCTLR_EL1_Type

val undefined_SCTLR_EL3_Type : unit -> SCTLR_EL3_Type

$[complete]
function undefined_SCTLR_EL3_Type () = struct SCTLR_EL3_Type { bits = undefined_bitvector(64) }

register SCTLR_EL3 : SCTLR_EL3_Type

val undefined_SCTLR_Type : unit -> SCTLR_Type

$[complete]
function undefined_SCTLR_Type () = struct SCTLR_Type { bits = undefined_bitvector(32) }

register _SCTLR_NS : SCTLR_Type

val SCTLR_NS_read : unit -> SCTLR_Type

$[complete]
function SCTLR_NS_read () = {
    var r : SCTLR_Type = _SCTLR_NS;
    r.bits[31 .. 0] = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(SCTLR_EL1.bits, 0, 32);
    return(r)
}

register SCTLR_S : SCTLR_Type

val SCTLR_read__2 : unit -> SCTLR_Type

$[complete]
function SCTLR_read__2 () = {
    var r : SCTLR_Type = undefined_SCTLR_Type();
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(ELUsingAArch32(EL3), $[overloaded { "name" = "==", "is_infix" = true }] eq_any(CurrentSecurityState(), SS_Secure)) then {
        r = SCTLR_S;
        r.bits[11] = Bit(0b1);
        r.bits[22] = Bit(0b1)
    } else {
        r = SCTLR_NS_read();
        r.bits[11] = Bit(0b1);
        r.bits[22] = Bit(0b1)
    };
    return(r)
}

val SCTLR_read : bitvector(2) -> SCTLRType

$[complete]
function SCTLR_read regime = {
    var r : bits(64) = undefined_bitvector(64);
    $[complete] match regime {
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL1) => {
          r = SCTLR_EL1.bits
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL2) => {
          r = SCTLR_EL2.bits
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL3) => {
          r = SCTLR_EL3.bits
      },
      _ => {
          Unreachable()
      }
    };
    return(Mk_SCTLRType(r))
}

val SCTLR_read__1 : unit -> SCTLRType

$[complete]
function SCTLR_read__1 () = {
    return(SCTLR_read(S1TranslationRegime__1()))
}

val ConditionHolds : bitvector(4) -> bool

$[complete]
function ConditionHolds cond = {
    var result : bool = undefined_bool();
    $[complete] match $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(cond, 3, 1) {
      0b000 => {
          result = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.Z, 0b1)
      },
      0b001 => {
          result = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.C, 0b1)
      },
      0b010 => {
          result = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.N, 0b1)
      },
      0b011 => {
          result = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.V, 0b1)
      },
      0b100 => {
          result = $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.C, 0b1), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.Z, 0b0))
      },
      0b101 => {
          result = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.N, PSTATE.V)
      },
      0b110 => {
          result = $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.N, PSTATE.V), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.Z, 0b0))
      },
      _ : bitvector(3) => {
          result = true
      }
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(cond, 0)], 0b1), $[overloaded { "name" = "!=", "is_infix" = true }] neq_bits(cond, 0b1111)) then {
        result = not_bool(result)
    };
    return(result)
}

val HaveNV2Ext : unit -> bool

$[complete]
function HaveNV2Ext () = {
    return(IsFeatureImplemented(FEAT_NV2))
}

val EL3SDDUndefPriority : unit -> bool

$[complete]
function EL3SDDUndefPriority () = {
    return($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool(Halted(), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_EDSCR_Type_SDD(EDSCR_read()), 0b1)), __IMPDEF_boolean("EL3 trap priority when SDD == '1'")))
}

val EL3SDDUndef : unit -> bool

$[complete]
function EL3SDDUndef () = {
    return($[overloaded { "name" = "&", "is_infix" = true }] and_bool(Halted(), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_EDSCR_Type_SDD(EDSCR_read()), 0b1)))
}

val undefined_GCSCRE0_EL1_Type : unit -> GCSCRE0_EL1_Type

$[complete]
function undefined_GCSCRE0_EL1_Type () = struct GCSCRE0_EL1_Type { bits = undefined_bitvector(64) }

register GCSCRE0_EL1 : GCSCRE0_EL1_Type

val GCSPCRSelected : bitvector(2) -> bool

$[complete]
function GCSPCRSelected el = {
    $[complete] match el {
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL0) => {
          return($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_GCSCRE0_EL1_Type_PCRSEL(GCSCRE0_EL1), 0b1))
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL1) => {
          return($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_GCSCR_EL1_Type_PCRSEL(GCSCR_EL1), 0b1))
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL2) => {
          return($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_GCSCR_EL2_Type_PCRSEL(GCSCR_EL2), 0b1))
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL3) => {
          return($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_GCSCR_EL3_Type_PCRSEL(GCSCR_EL3), 0b1))
      },
      _ => ()
    };
    Unreachable();
    return(true)
}

val undefined_HCRX_EL2_Type : unit -> HCRX_EL2_Type

$[complete]
function undefined_HCRX_EL2_Type () = struct HCRX_EL2_Type { bits = undefined_bitvector(64) }

register HCRX_EL2 : HCRX_EL2_Type

val HaveFeatHCX : unit -> bool

$[complete]
function HaveFeatHCX () = {
    return(IsFeatureImplemented(FEAT_HCX))
}

val IsHCRXEL2Enabled : unit -> bool

$[complete]
function IsHCRXEL2Enabled () = {
    if not_bool(HaveFeatHCX()) then {
        return(false)
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveEL(EL3), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_SCR_EL3_Type_HXEn(SCR_EL3), 0b0)) then {
        return(false)
    };
    return(EL2Enabled())
}

val GCSEnabled : bitvector(2) -> bool

$[complete]
function GCSEnabled el = {
    if UsingAArch32() then {
        return(false)
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveEL(EL3), $[overloaded { "name" = "!=", "is_infix" = true }] neq_bits(el, EL3)), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_SCR_EL3_Type_GCSEn(SCR_EL3), 0b0)) then {
        return(false)
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL0), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL1)), EL2Enabled()), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_HCR_EL2_Type_TGE(HCR_EL2), 0b0), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_HCR_EL2_Type_E2H(HCR_EL2), 0b0))), $[overloaded { "name" = "|", "is_infix" = true }] or_bool(not_bool(IsHCRXEL2Enabled()), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_HCRX_EL2_Type_GCSEn(HCRX_EL2), 0b0))) then {
        return(false)
    };
    return(GCSPCRSelected(el))
}

val BigEndian : AccessType -> bool

$[complete]
function BigEndian acctype = {
    var bigend : bool = undefined_bool();
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveNV2Ext(), $[overloaded { "name" = "==", "is_infix" = true }] eq_any(acctype, AccessType_NV2)) then {
        return($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_SCTLR_EL2_Type_EE(SCTLR_EL2), 0b1))
    };
    if UsingAArch32() then {
        bigend = $[overloaded { "name" = "!=", "is_infix" = true }] neq_bits(PSTATE.E, 0b0)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL0) then {
        bigend = $[overloaded { "name" = "!=", "is_infix" = true }] neq_bits(_get_SCTLRType_E0E(SCTLR_read__1()), 0b0)
    } else {
        bigend = $[overloaded { "name" = "!=", "is_infix" = true }] neq_bits(_get_SCTLRType_EE(SCTLR_read__1()), 0b0)
    };
    return(bigend)
}

overload BigEndianReverse = {reverse_endianness}

val undefined_MPAM2_EL2_Type : unit -> MPAM2_EL2_Type

$[complete]
function undefined_MPAM2_EL2_Type () = struct MPAM2_EL2_Type { bits = undefined_bitvector(64) }

$[fix_location]
val _get_MPAM2_EL2_Type_ALTSP_EL2 : MPAM2_EL2_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_MPAM2_EL2_Type_ALTSP_EL2 v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 55, 55)

overload _mod_ALTSP_EL2 = {_get_MPAM2_EL2_Type_ALTSP_EL2}

$[fix_location]
val _get_MPAM2_EL2_Type_ALTSP_HFC : MPAM2_EL2_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_MPAM2_EL2_Type_ALTSP_HFC v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 56, 56)

$[fix_location]
val _get_MPAM3_EL3_Type_ALTSP_HFC : MPAM3_EL3_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_MPAM3_EL3_Type_ALTSP_HFC v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 56, 56)

overload _mod_ALTSP_HFC = {_get_MPAM2_EL2_Type_ALTSP_HFC}

overload _mod_ALTSP_HFC = {_get_MPAM3_EL3_Type_ALTSP_HFC}

$[fix_location]
val _get_MPAM2_EL2_Type_MPAMEN : MPAM2_EL2_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_MPAM2_EL2_Type_MPAMEN v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 63, 63)

$[fix_location]
val _get_MPAM1_EL1_Type_MPAMEN : MPAM1_EL1_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_MPAM1_EL1_Type_MPAMEN v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 63, 63)

$[fix_location]
val _get_MPAM3_EL3_Type_MPAMEN : MPAM3_EL3_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_MPAM3_EL3_Type_MPAMEN v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 63, 63)

overload _mod_MPAMEN = {_get_MPAM2_EL2_Type_MPAMEN}

overload _mod_MPAMEN = {_get_MPAM3_EL3_Type_MPAMEN}

overload _mod_MPAMEN = {_get_MPAM1_EL1_Type_MPAMEN}

$[fix_location]
val _get_MPAM2_EL2_Type_PARTID_D : MPAM2_EL2_Type -> bitvector(16)

$[complete]
$[fix_location]
function _get_MPAM2_EL2_Type_PARTID_D v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 31, 16)

$[fix_location]
val _get_MPAM0_EL1_Type_PARTID_D : MPAM0_EL1_Type -> bitvector(16)

$[complete]
$[fix_location]
function _get_MPAM0_EL1_Type_PARTID_D v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 31, 16)

$[fix_location]
val _get_MPAM1_EL1_Type_PARTID_D : MPAM1_EL1_Type -> bitvector(16)

$[complete]
$[fix_location]
function _get_MPAM1_EL1_Type_PARTID_D v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 31, 16)

$[fix_location]
val _get_MPAM3_EL3_Type_PARTID_D : MPAM3_EL3_Type -> bitvector(16)

$[complete]
$[fix_location]
function _get_MPAM3_EL3_Type_PARTID_D v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 31, 16)

$[fix_location]
val _get_MPAMSM_EL1_Type_PARTID_D : MPAMSM_EL1_Type -> bitvector(16)

$[complete]
$[fix_location]
function _get_MPAMSM_EL1_Type_PARTID_D v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 31, 16)

overload _mod_PARTID_D = {_get_MPAM2_EL2_Type_PARTID_D}

overload _mod_PARTID_D = {_get_MPAM3_EL3_Type_PARTID_D}

overload _mod_PARTID_D = {_get_MPAM1_EL1_Type_PARTID_D}

overload _mod_PARTID_D = {_get_MPAM0_EL1_Type_PARTID_D}

overload _mod_PARTID_D = {_get_MPAMSM_EL1_Type_PARTID_D}

$[fix_location]
val _get_MPAM2_EL2_Type_PARTID_I : MPAM2_EL2_Type -> bitvector(16)

$[complete]
$[fix_location]
function _get_MPAM2_EL2_Type_PARTID_I v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 15, 0)

$[fix_location]
val _get_MPAM0_EL1_Type_PARTID_I : MPAM0_EL1_Type -> bitvector(16)

$[complete]
$[fix_location]
function _get_MPAM0_EL1_Type_PARTID_I v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 15, 0)

$[fix_location]
val _get_MPAM1_EL1_Type_PARTID_I : MPAM1_EL1_Type -> bitvector(16)

$[complete]
$[fix_location]
function _get_MPAM1_EL1_Type_PARTID_I v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 15, 0)

$[fix_location]
val _get_MPAM3_EL3_Type_PARTID_I : MPAM3_EL3_Type -> bitvector(16)

$[complete]
$[fix_location]
function _get_MPAM3_EL3_Type_PARTID_I v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 15, 0)

overload _mod_PARTID_I = {_get_MPAM2_EL2_Type_PARTID_I}

overload _mod_PARTID_I = {_get_MPAM3_EL3_Type_PARTID_I}

overload _mod_PARTID_I = {_get_MPAM1_EL1_Type_PARTID_I}

overload _mod_PARTID_I = {_get_MPAM0_EL1_Type_PARTID_I}

$[fix_location]
val _get_MPAM2_EL2_Type_PMG_D : MPAM2_EL2_Type -> bitvector(8)

$[complete]
$[fix_location]
function _get_MPAM2_EL2_Type_PMG_D v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 47, 40)

$[fix_location]
val _get_MPAM0_EL1_Type_PMG_D : MPAM0_EL1_Type -> bitvector(8)

$[complete]
$[fix_location]
function _get_MPAM0_EL1_Type_PMG_D v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 47, 40)

$[fix_location]
val _get_MPAM1_EL1_Type_PMG_D : MPAM1_EL1_Type -> bitvector(8)

$[complete]
$[fix_location]
function _get_MPAM1_EL1_Type_PMG_D v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 47, 40)

$[fix_location]
val _get_MPAM3_EL3_Type_PMG_D : MPAM3_EL3_Type -> bitvector(8)

$[complete]
$[fix_location]
function _get_MPAM3_EL3_Type_PMG_D v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 47, 40)

$[fix_location]
val _get_MPAMSM_EL1_Type_PMG_D : MPAMSM_EL1_Type -> bitvector(8)

$[complete]
$[fix_location]
function _get_MPAMSM_EL1_Type_PMG_D v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 47, 40)

overload _mod_PMG_D = {_get_MPAM2_EL2_Type_PMG_D}

overload _mod_PMG_D = {_get_MPAM3_EL3_Type_PMG_D}

overload _mod_PMG_D = {_get_MPAM1_EL1_Type_PMG_D}

overload _mod_PMG_D = {_get_MPAM0_EL1_Type_PMG_D}

overload _mod_PMG_D = {_get_MPAMSM_EL1_Type_PMG_D}

$[fix_location]
val _get_MPAM2_EL2_Type_PMG_I : MPAM2_EL2_Type -> bitvector(8)

$[complete]
$[fix_location]
function _get_MPAM2_EL2_Type_PMG_I v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 39, 32)

$[fix_location]
val _get_MPAM0_EL1_Type_PMG_I : MPAM0_EL1_Type -> bitvector(8)

$[complete]
$[fix_location]
function _get_MPAM0_EL1_Type_PMG_I v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 39, 32)

$[fix_location]
val _get_MPAM1_EL1_Type_PMG_I : MPAM1_EL1_Type -> bitvector(8)

$[complete]
$[fix_location]
function _get_MPAM1_EL1_Type_PMG_I v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 39, 32)

$[fix_location]
val _get_MPAM3_EL3_Type_PMG_I : MPAM3_EL3_Type -> bitvector(8)

$[complete]
$[fix_location]
function _get_MPAM3_EL3_Type_PMG_I v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 39, 32)

overload _mod_PMG_I = {_get_MPAM2_EL2_Type_PMG_I}

overload _mod_PMG_I = {_get_MPAM3_EL3_Type_PMG_I}

overload _mod_PMG_I = {_get_MPAM1_EL1_Type_PMG_I}

overload _mod_PMG_I = {_get_MPAM0_EL1_Type_PMG_I}

register MPAM2_EL2 : MPAM2_EL2_Type

val undefined_MPAM3_EL3_Type : unit -> MPAM3_EL3_Type

$[complete]
function undefined_MPAM3_EL3_Type () = struct MPAM3_EL3_Type { bits = undefined_bitvector(64) }

$[fix_location]
val _get_MPAM3_EL3_Type_ALTSP_EL3 : MPAM3_EL3_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_MPAM3_EL3_Type_ALTSP_EL3 v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 55, 55)

overload _mod_ALTSP_EL3 = {_get_MPAM3_EL3_Type_ALTSP_EL3}

$[fix_location]
val _get_MPAM3_EL3_Type_ALTSP_HEN : MPAM3_EL3_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_MPAM3_EL3_Type_ALTSP_HEN v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 57, 57)

overload _mod_ALTSP_HEN = {_get_MPAM3_EL3_Type_ALTSP_HEN}

$[fix_location]
val _get_MPAM3_EL3_Type_FORCE_NS : MPAM3_EL3_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_MPAM3_EL3_Type_FORCE_NS v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 60, 60)

overload _mod_FORCE_NS = {_get_MPAM3_EL3_Type_FORCE_NS}

$[fix_location]
val _get_MPAM3_EL3_Type_RT_ALTSP_NS : MPAM3_EL3_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_MPAM3_EL3_Type_RT_ALTSP_NS v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 52, 52)

overload _mod_RT_ALTSP_NS = {_get_MPAM3_EL3_Type_RT_ALTSP_NS}

$[fix_location]
val _get_MPAM3_EL3_Type_SDEFLT : MPAM3_EL3_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_MPAM3_EL3_Type_SDEFLT v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 61, 61)

overload _mod_SDEFLT = {_get_MPAM3_EL3_Type_SDEFLT}

register _MPAM3_EL3 : MPAM3_EL3_Type

val MPAM3_EL3_read : unit -> MPAM3_EL3_Type

$[complete]
function MPAM3_EL3_read () = {
    var r : MPAM3_EL3_Type = _MPAM3_EL3;
    r.bits[63] = Bit($[overloaded { "name" = "Slice", "is_infix" = false }] slice(MPAM2_EL2.bits, 63, 1));
    return(r)
}

val undefined_MPAM1_EL1_Type : unit -> MPAM1_EL1_Type

$[complete]
function undefined_MPAM1_EL1_Type () = struct MPAM1_EL1_Type { bits = undefined_bitvector(64) }

register _MPAM1_EL1 : MPAM1_EL1_Type

val MPAM1_EL1_read : unit -> MPAM1_EL1_Type

$[complete]
function MPAM1_EL1_read () = {
    var r : MPAM1_EL1_Type = _MPAM1_EL1;
    if HaveEL(EL3) then {
        r.bits[63] = Bit($[overloaded { "name" = "Slice", "is_infix" = false }] slice(MPAM3_EL3_read().bits, 63, 1))
    } else {
        r.bits[63] = Bit($[overloaded { "name" = "Slice", "is_infix" = false }] slice(MPAM2_EL2.bits, 63, 1))
    };
    return(r)
}

val MPAMisEnabled : unit -> bool

$[complete]
function MPAMisEnabled () = {
    let el : bits(2) = HighestEL();
    $[complete] match el {
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL3) => {
          return($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_MPAM3_EL3_Type_MPAMEN(MPAM3_EL3_read()), 0b1))
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL2) => {
          return($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_MPAM2_EL2_Type_MPAMEN(MPAM2_EL2), 0b1))
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL1) => {
          return($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_MPAM1_EL1_Type_MPAMEN(MPAM1_EL1_read()), 0b1))
      },
      _ => {
          return(undefined_bool() : bool)
      }
    }
}

val UsePrimarySpaceEL10 : unit -> bool

$[complete]
function UsePrimarySpaceEL10 () = {
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_MPAM3_EL3_Type_ALTSP_HEN(MPAM3_EL3_read()), 0b0) then {
        return($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_MPAM3_EL3_Type_ALTSP_HFC(MPAM3_EL3_read()), 0b0))
    };
    return($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool(not_bool(MPAMisEnabled()), not_bool(EL2Enabled())), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_MPAM2_EL2_Type_ALTSP_HFC(MPAM2_EL2), 0b0)))
}

val UsePrimarySpaceEL2 : unit -> bool

$[complete]
function UsePrimarySpaceEL2 () = {
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_MPAM3_EL3_Type_ALTSP_HEN(MPAM3_EL3_read()), 0b0) then {
        return($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_MPAM3_EL3_Type_ALTSP_HFC(MPAM3_EL3_read()), 0b0))
    };
    return($[overloaded { "name" = "|", "is_infix" = true }] or_bool(not_bool(MPAMisEnabled()), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_MPAM2_EL2_Type_ALTSP_EL2(MPAM2_EL2), 0b0)))
}

val AltPIdRealm : (bitvector(2), PARTIDspaceType) -> PARTIDspaceType

$[complete]
function AltPIdRealm (el, primaryPIdSpace) = {
    var PIdSpace : PARTIDspaceType = primaryPIdSpace;
    $[complete] match el {
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL0) => {
          if ELIsInHost(EL0) then {
              if not_bool(UsePrimarySpaceEL2()) then {
                  PIdSpace = PIdSpace_NonSecure
              };
              ()
          } else if not_bool(UsePrimarySpaceEL10()) then {
              PIdSpace = PIdSpace_NonSecure
          } else ()
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL1) => {
          if not_bool(UsePrimarySpaceEL10()) then {
              PIdSpace = PIdSpace_NonSecure
          };
          ()
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL2) => {
          if not_bool(UsePrimarySpaceEL2()) then {
              PIdSpace = PIdSpace_NonSecure
          };
          ()
      },
      _ => {
          Unreachable()
      }
    };
    return(PIdSpace)
}

val AltPIdSecure : (bitvector(2), PARTIDspaceType) -> PARTIDspaceType

$[complete]
function AltPIdSecure (el, primaryPIdSpace) = {
    var PIdSpace : PARTIDspaceType = primaryPIdSpace;
    let el2en : bool = EL2Enabled();
    $[complete] match el {
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL0) => {
          if el2en then {
              if ELIsInHost(EL0) then {
                  if not_bool(UsePrimarySpaceEL2()) then {
                      PIdSpace = PIdSpace_NonSecure
                  };
                  ()
              } else if not_bool(UsePrimarySpaceEL10()) then {
                  PIdSpace = PIdSpace_NonSecure
              } else ()
          } else if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_MPAM3_EL3_Type_ALTSP_HEN(MPAM3_EL3_read()), 0b0), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_MPAM3_EL3_Type_ALTSP_HFC(MPAM3_EL3_read()), 0b1)) then {
              PIdSpace = PIdSpace_NonSecure
          } else ()
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL1) => {
          if el2en then {
              if not_bool(UsePrimarySpaceEL10()) then {
                  PIdSpace = PIdSpace_NonSecure
              };
              ()
          } else if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_MPAM3_EL3_Type_ALTSP_HEN(MPAM3_EL3_read()), 0b0), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_MPAM3_EL3_Type_ALTSP_HFC(MPAM3_EL3_read()), 0b1)) then {
              PIdSpace = PIdSpace_NonSecure
          } else ()
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL2) => {
          if not_bool(UsePrimarySpaceEL2()) then {
              PIdSpace = PIdSpace_NonSecure
          };
          ()
      },
      _ => {
          Unreachable()
      }
    };
    return(PIdSpace)
}

val AltPARTIDspace : (bitvector(2), SecurityState, PARTIDspaceType) -> PARTIDspaceType

$[complete]
function AltPARTIDspace (el, security, primaryPIdSpace) = {
    $[complete] match security {
      SS_NonSecure => {
          assert($[overloaded { "name" = "!=", "is_infix" = true }] neq_bits(el, EL3), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:11334.26-11334.27");
          return(primaryPIdSpace)
      },
      SS_Secure => {
          assert($[overloaded { "name" = "!=", "is_infix" = true }] neq_bits(el, EL3), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:11338.26-11338.27");
          if $[overloaded { "name" = "==", "is_infix" = true }] eq_any(primaryPIdSpace, PIdSpace_NonSecure) then {
              return(primaryPIdSpace)
          };
          return(AltPIdSecure(el, primaryPIdSpace))
      },
      SS_Root => {
          assert($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL3), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:11345.26-11345.27");
          if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_MPAM3_EL3_Type_ALTSP_EL3(MPAM3_EL3_read()), 0b1) then {
              if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_MPAM3_EL3_Type_RT_ALTSP_NS(MPAM3_EL3_read()), 0b1) then {
                  return(PIdSpace_NonSecure)
              } else {
                  return(PIdSpace_Secure)
              }
          } else {
              return(primaryPIdSpace)
          }
      },
      SS_Realm => {
          assert($[overloaded { "name" = "!=", "is_infix" = true }] neq_bits(el, EL3), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:11357.26-11357.27");
          return(AltPIdRealm(el, primaryPIdSpace))
      },
      _ => {
          Unreachable();
          return(undefined_PARTIDspaceType() : PARTIDspaceType)
      }
    }
}

val DefaultMPAMinfo : PARTIDspaceType -> MPAMinfo

$[complete]
function DefaultMPAMinfo partidspace = {
    var DefaultInfo : MPAMinfo = undefined_MPAMinfo();
    DefaultInfo.mpam_sp = partidspace;
    DefaultInfo.partid = DefaultPARTID;
    DefaultInfo.pmg = DefaultPMG;
    return(DefaultInfo)
}

val HaveMPAMv0p1Ext : unit -> bool

$[complete]
function HaveMPAMv0p1Ext () = {
    return(IsFeatureImplemented(FEAT_MPAMv0p1))
}

val HaveMPAMv1p1Ext : unit -> bool

$[complete]
function HaveMPAMv1p1Ext () = {
    return(IsFeatureImplemented(FEAT_MPAMv1p1))
}

val undefined_MPAMIDR_EL1_Type : unit -> MPAMIDR_EL1_Type

$[complete]
function undefined_MPAMIDR_EL1_Type () = struct MPAMIDR_EL1_Type { bits = undefined_bitvector(64) }

$[fix_location]
val _get_MPAMIDR_EL1_Type_HAS_ALTSP : MPAMIDR_EL1_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_MPAMIDR_EL1_Type_HAS_ALTSP v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 57, 57)

overload _mod_HAS_ALTSP = {_get_MPAMIDR_EL1_Type_HAS_ALTSP}

$[fix_location]
val _get_MPAMIDR_EL1_Type_HAS_FORCE_NS : MPAMIDR_EL1_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_MPAMIDR_EL1_Type_HAS_FORCE_NS v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 60, 60)

overload _mod_HAS_FORCE_NS = {_get_MPAMIDR_EL1_Type_HAS_FORCE_NS}

$[fix_location]
val _get_MPAMIDR_EL1_Type_HAS_HCR : MPAMIDR_EL1_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_MPAMIDR_EL1_Type_HAS_HCR v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 17, 17)

overload _mod_HAS_HCR = {_get_MPAMIDR_EL1_Type_HAS_HCR}

$[fix_location]
val _get_MPAMIDR_EL1_Type_HAS_SDEFLT : MPAMIDR_EL1_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_MPAMIDR_EL1_Type_HAS_SDEFLT v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 61, 61)

overload _mod_HAS_SDEFLT = {_get_MPAMIDR_EL1_Type_HAS_SDEFLT}

$[fix_location]
val _get_MPAMIDR_EL1_Type_PARTID_MAX : MPAMIDR_EL1_Type -> bitvector(16)

$[complete]
$[fix_location]
function _get_MPAMIDR_EL1_Type_PARTID_MAX v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 15, 0)

overload _mod_PARTID_MAX = {_get_MPAMIDR_EL1_Type_PARTID_MAX}

$[fix_location]
val _get_MPAMIDR_EL1_Type_PMG_MAX : MPAMIDR_EL1_Type -> bitvector(8)

$[complete]
$[fix_location]
function _get_MPAMIDR_EL1_Type_PMG_MAX v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 39, 32)

overload _mod_PMG_MAX = {_get_MPAMIDR_EL1_Type_PMG_MAX}

$[fix_location]
val _get_MPAMIDR_EL1_Type_VPMR_MAX : MPAMIDR_EL1_Type -> bitvector(3)

$[complete]
$[fix_location]
function _get_MPAMIDR_EL1_Type_VPMR_MAX v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 20, 18)

overload _mod_VPMR_MAX = {_get_MPAMIDR_EL1_Type_VPMR_MAX}

register MPAMIDR_EL1 : MPAMIDR_EL1_Type

val PARTIDspaceFromSS : SecurityState -> PARTIDspaceType

$[complete]
function PARTIDspaceFromSS security = {
    $[complete] match security {
      SS_NonSecure => {
          return(PIdSpace_NonSecure)
      },
      SS_Root => {
          return(PIdSpace_Root)
      },
      SS_Realm => {
          return(PIdSpace_Realm)
      },
      SS_Secure => {
          return(PIdSpace_Secure)
      },
      _ => {
          Unreachable();
          return(undefined_PARTIDspaceType() : PARTIDspaceType)
      }
    }
}

val undefined_MPAMHCR_EL2_Type : unit -> MPAMHCR_EL2_Type

$[complete]
function undefined_MPAMHCR_EL2_Type () = struct MPAMHCR_EL2_Type { bits = undefined_bitvector(64) }

$[fix_location]
val _get_MPAMHCR_EL2_Type_EL0_VPMEN : MPAMHCR_EL2_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_MPAMHCR_EL2_Type_EL0_VPMEN v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 0, 0)

overload _mod_EL0_VPMEN = {_get_MPAMHCR_EL2_Type_EL0_VPMEN}

$[fix_location]
val _get_MPAMHCR_EL2_Type_EL1_VPMEN : MPAMHCR_EL2_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_MPAMHCR_EL2_Type_EL1_VPMEN v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 1, 1)

overload _mod_EL1_VPMEN = {_get_MPAMHCR_EL2_Type_EL1_VPMEN}

$[fix_location]
val _get_MPAMHCR_EL2_Type_GSTAPP_PLK : MPAMHCR_EL2_Type -> bitvector(1)

$[complete]
$[fix_location]
function _get_MPAMHCR_EL2_Type_GSTAPP_PLK v = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(v.bits, 8, 8)

overload _mod_GSTAPP_PLK = {_get_MPAMHCR_EL2_Type_GSTAPP_PLK}

register MPAMHCR_EL2 : MPAMHCR_EL2_Type

val undefined_MPAMVPM0_EL2_Type : unit -> MPAMVPM0_EL2_Type

$[complete]
function undefined_MPAMVPM0_EL2_Type () = struct MPAMVPM0_EL2_Type { bits = undefined_bitvector(64) }

register MPAMVPM0_EL2 : MPAMVPM0_EL2_Type

val undefined_MPAMVPMV_EL2_Type : unit -> MPAMVPMV_EL2_Type

$[complete]
function undefined_MPAMVPMV_EL2_Type () = struct MPAMVPMV_EL2_Type { bits = undefined_bitvector(64) }

register MPAMVPMV_EL2 : MPAMVPMV_EL2_Type

val undefined_MPAMVPM1_EL2_Type : unit -> MPAMVPM1_EL2_Type

$[complete]
function undefined_MPAMVPM1_EL2_Type () = struct MPAMVPM1_EL2_Type { bits = undefined_bitvector(64) }

register MPAMVPM1_EL2 : MPAMVPM1_EL2_Type

val undefined_MPAMVPM2_EL2_Type : unit -> MPAMVPM2_EL2_Type

$[complete]
function undefined_MPAMVPM2_EL2_Type () = struct MPAMVPM2_EL2_Type { bits = undefined_bitvector(64) }

register MPAMVPM2_EL2 : MPAMVPM2_EL2_Type

val undefined_MPAMVPM3_EL2_Type : unit -> MPAMVPM3_EL2_Type

$[complete]
function undefined_MPAMVPM3_EL2_Type () = struct MPAMVPM3_EL2_Type { bits = undefined_bitvector(64) }

register MPAMVPM3_EL2 : MPAMVPM3_EL2_Type

val undefined_MPAMVPM4_EL2_Type : unit -> MPAMVPM4_EL2_Type

$[complete]
function undefined_MPAMVPM4_EL2_Type () = struct MPAMVPM4_EL2_Type { bits = undefined_bitvector(64) }

register MPAMVPM4_EL2 : MPAMVPM4_EL2_Type

val undefined_MPAMVPM5_EL2_Type : unit -> MPAMVPM5_EL2_Type

$[complete]
function undefined_MPAMVPM5_EL2_Type () = struct MPAMVPM5_EL2_Type { bits = undefined_bitvector(64) }

register MPAMVPM5_EL2 : MPAMVPM5_EL2_Type

val undefined_MPAMVPM6_EL2_Type : unit -> MPAMVPM6_EL2_Type

$[complete]
function undefined_MPAMVPM6_EL2_Type () = struct MPAMVPM6_EL2_Type { bits = undefined_bitvector(64) }

register MPAMVPM6_EL2 : MPAMVPM6_EL2_Type

val undefined_MPAMVPM7_EL2_Type : unit -> MPAMVPM7_EL2_Type

$[complete]
function undefined_MPAMVPM7_EL2_Type () = struct MPAMVPM7_EL2_Type { bits = undefined_bitvector(64) }

register MPAMVPM7_EL2 : MPAMVPM7_EL2_Type

val mapvpmw : forall ('vpartid : Int). int('vpartid) -> bitvector(16)

$[complete]
function mapvpmw vpartid = {
    var vpmw : bits(64) = undefined_bitvector(64);
    let 'wd = $[overloaded { "name" = "DIV", "is_infix" = false }] fdiv_int(vpartid, 4);
    $[complete] match wd {
      0 => {
          vpmw = MPAMVPM0_EL2.bits
      },
      1 => {
          vpmw = MPAMVPM1_EL2.bits
      },
      2 => {
          vpmw = MPAMVPM2_EL2.bits
      },
      3 => {
          vpmw = MPAMVPM3_EL2.bits
      },
      4 => {
          vpmw = MPAMVPM4_EL2.bits
      },
      5 => {
          vpmw = MPAMVPM5_EL2.bits
      },
      6 => {
          vpmw = MPAMVPM6_EL2.bits
      },
      7 => {
          vpmw = MPAMVPM7_EL2.bits
      },
      _ => {
          vpmw = Zeros(64)
      }
    };
    let vpmw = vpmw;
    let 'vpme_lsb = $[overloaded { "name" = "*", "is_infix" = true }] mult_atom($[overloaded { "name" = "MOD", "is_infix" = false }] fmod_int(vpartid, 4), 16);
    return($[overloaded { "name" = "Slice", "is_infix" = false }] slice(vpmw, vpme_lsb, 16))
}

val MAP_vPARTID : bitvector(16) -> (bitvector(16), bool)

$[complete]
function MAP_vPARTID vpartid = {
    var ret : PARTIDtype = undefined_bitvector(16);
    var err : bool = undefined_bool();
    var virt : int = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(vpartid);
    let 'vpmrmax = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(_get_MPAMIDR_EL1_Type_VPMR_MAX(MPAMIDR_EL1));
    let 'vpartid_max = $[overloaded { "name" = "+", "is_infix" = true }] add_atom($[overloaded { "name" = "<<", "is_infix" = true }] _shl_int(vpmrmax, 2), 3);
    if $[overloaded { "name" = ">", "is_infix" = true }] gt_int($[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(vpartid), vpartid_max) then {
        virt = $[overloaded { "name" = "MOD", "is_infix" = false }] fmod_int(virt, $[overloaded { "name" = "+", "is_infix" = true }] add_atom(vpartid_max, 1))
    };
    let 'virt = virt;
    assert(and_bool(lteq_int(0, $[overloaded { "name" = "__size", "is_infix" = false }] __id(virt)), lt_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(virt), 64)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:11606.48-11606.49");
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(MPAMVPMV_EL2.bits, virt)], 0b1) then {
        ret = mapvpmw(virt);
        err = false
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(MPAMVPMV_EL2.bits, 0)], 0b1) then {
        ret = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(MPAMVPM0_EL2.bits, 0, 16);
        err = false
    } else {
        ret = DefaultPARTID;
        err = true
    };
    let 'partid_max = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(_get_MPAMIDR_EL1_Type_PARTID_MAX(MPAMIDR_EL1));
    if $[overloaded { "name" = ">", "is_infix" = true }] gt_int($[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(ret), partid_max) then {
        ret = DefaultPARTID;
        err = true
    };
    let err = err;
    let ret = ret;
    return((ret, err))
}

val MPAMisVirtual : bitvector(2) -> bool

$[complete]
function MPAMisVirtual el = {
    return($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_MPAMIDR_EL1_Type_HAS_HCR(MPAMIDR_EL1), 0b1), EL2Enabled()), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL0), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_MPAMHCR_EL2_Type_EL0_VPMEN(MPAMHCR_EL2), 0b1)), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_HCR_EL2_Type_E2H(HCR_EL2), 0b0), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_HCR_EL2_Type_TGE(HCR_EL2), 0b0))), $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL1), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_MPAMHCR_EL2_Type_EL1_VPMEN(MPAMHCR_EL2), 0b1)))))
}

val undefined_MPAM0_EL1_Type : unit -> MPAM0_EL1_Type

$[complete]
function undefined_MPAM0_EL1_Type () = struct MPAM0_EL1_Type { bits = undefined_bitvector(64) }

register MPAM0_EL1 : MPAM0_EL1_Type

val undefined_MPAMSM_EL1_Type : unit -> MPAMSM_EL1_Type

$[complete]
function undefined_MPAMSM_EL1_Type () = struct MPAMSM_EL1_Type { bits = undefined_bitvector(64) }

register MPAMSM_EL1 : MPAMSM_EL1_Type

val getMPAM_PARTID : forall ('InD : Bool) ('InSM : Bool).
  (bitvector(2), bool('InD), bool('InSM)) -> bitvector(16)

$[complete]
function getMPAM_PARTID (MPAMn, InD, InSM) = {
    var partid : PARTIDtype = undefined_bitvector(16);
    let el2avail : bool = EL2Enabled();
    if InSM then {
        partid = _get_MPAMSM_EL1_Type_PARTID_D(MPAMSM_EL1);
        return(partid)
    };
    if InD then {
        $[complete] match MPAMn {
          0b11 => {
              partid = _get_MPAM3_EL3_Type_PARTID_I(MPAM3_EL3_read())
          },
          0b10 => {
              partid = if el2avail then _get_MPAM2_EL2_Type_PARTID_I(MPAM2_EL2)
              else
                Zeros(16)
          },
          0b01 => {
              partid = _get_MPAM1_EL1_Type_PARTID_I(MPAM1_EL1_read())
          },
          0b00 => {
              partid = _get_MPAM0_EL1_Type_PARTID_I(MPAM0_EL1)
          },
          _ => {
              partid = __UNKNOWN_PARTIDtype()
          }
        }
    } else {
        $[complete] match MPAMn {
          0b11 => {
              partid = _get_MPAM3_EL3_Type_PARTID_D(MPAM3_EL3_read())
          },
          0b10 => {
              partid = if el2avail then _get_MPAM2_EL2_Type_PARTID_D(MPAM2_EL2)
              else
                Zeros(16)
          },
          0b01 => {
              partid = _get_MPAM1_EL1_Type_PARTID_D(MPAM1_EL1_read())
          },
          0b00 => {
              partid = _get_MPAM0_EL1_Type_PARTID_D(MPAM0_EL1)
          },
          _ => {
              partid = __UNKNOWN_PARTIDtype()
          }
        }
    };
    return(partid)
}

val genPARTID : forall ('InD : Bool) ('InSM : Bool).
  (bitvector(2), bool('InD), bool('InSM)) -> (bitvector(16), bool)

$[complete]
function genPARTID (el, InD, InSM) = {
    let partidel : PARTIDtype = getMPAM_PARTID(el, InD, InSM);
    let partid_max : PARTIDtype = _get_MPAMIDR_EL1_Type_PARTID_MAX(MPAMIDR_EL1);
    if $[overloaded { "name" = ">", "is_infix" = true }] gt_int($[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(partidel), $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(partid_max)) then {
        return((DefaultPARTID, true))
    };
    if MPAMisVirtual(el) then {
        return(MAP_vPARTID(partidel))
    } else {
        return((partidel, false))
    }
}

val getMPAM_PMG : forall ('InD : Bool) ('InSM : Bool).
  (bitvector(2), bool('InD), bool('InSM)) -> bitvector(8)

$[complete]
function getMPAM_PMG (MPAMn, InD, InSM) = {
    var pmg : PMGtype = undefined_bitvector(8);
    let el2avail : bool = EL2Enabled();
    if InSM then {
        pmg = _get_MPAMSM_EL1_Type_PMG_D(MPAMSM_EL1);
        return(pmg)
    };
    if InD then {
        $[complete] match MPAMn {
          0b11 => {
              pmg = _get_MPAM3_EL3_Type_PMG_I(MPAM3_EL3_read())
          },
          0b10 => {
              pmg = if el2avail then _get_MPAM2_EL2_Type_PMG_I(MPAM2_EL2) else
                Zeros(8)
          },
          0b01 => {
              pmg = _get_MPAM1_EL1_Type_PMG_I(MPAM1_EL1_read())
          },
          0b00 => {
              pmg = _get_MPAM0_EL1_Type_PMG_I(MPAM0_EL1)
          },
          _ => {
              pmg = __UNKNOWN_PMGtype()
          }
        }
    } else {
        $[complete] match MPAMn {
          0b11 => {
              pmg = _get_MPAM3_EL3_Type_PMG_D(MPAM3_EL3_read())
          },
          0b10 => {
              pmg = if el2avail then _get_MPAM2_EL2_Type_PMG_D(MPAM2_EL2) else
                Zeros(8)
          },
          0b01 => {
              pmg = _get_MPAM1_EL1_Type_PMG_D(MPAM1_EL1_read())
          },
          0b00 => {
              pmg = _get_MPAM0_EL1_Type_PMG_D(MPAM0_EL1)
          },
          _ => {
              pmg = __UNKNOWN_PMGtype()
          }
        }
    };
    return(pmg)
}

val genPMG : forall ('InD : Bool) ('InSM : Bool) ('partid_err : Bool).
  (bitvector(2), bool('InD), bool('InSM), bool('partid_err)) -> bitvector(8)

$[complete]
function genPMG (el, InD, InSM, partid_err) = {
    let 'pmg_max = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(_get_MPAMIDR_EL1_Type_PMG_MAX(MPAMIDR_EL1));
    if partid_err then {
        return(DefaultPMG)
    };
    let groupel : PMGtype = getMPAM_PMG(el, InD, InSM);
    if $[overloaded { "name" = "<=", "is_infix" = true }] lteq_int($[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(groupel), pmg_max) then {
        return(groupel)
    };
    return(DefaultPMG)
}

val genMPAM : forall ('InD : Bool) ('InSM : Bool).
  (bitvector(2), bool('InD), bool('InSM), PARTIDspaceType) -> MPAMinfo

$[complete]
function genMPAM (el, InD, InSM, pspace) = {
    var returninfo : MPAMinfo = undefined_MPAMinfo();
    var partidel : PARTIDtype = undefined_bitvector(16);
    var perr : bool = undefined_bool();
    let gstplk : bool = $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL0), EL2Enabled()), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_MPAMHCR_EL2_Type_GSTAPP_PLK(MPAMHCR_EL2), 0b1)), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_HCR_EL2_Type_TGE(HCR_EL2), 0b0));
    let eff_el : bits(2) = if gstplk then EL1 else el;
    (partidel, perr) = genPARTID(eff_el, InD, InSM);
    let groupel : PMGtype = genPMG(eff_el, InD, InSM, perr);
    returninfo.mpam_sp = pspace;
    returninfo.partid = partidel;
    returninfo.pmg = groupel;
    return(returninfo)
}

val GenMPAMatEL : (AccessType, bitvector(2)) -> MPAMinfo

$[complete]
function GenMPAMatEL (acctype, el) = {
    var mpamEL : bits(2) = undefined_bitvector(2);
    var validEL_name : bool = false;
    let security : SecurityState = SecurityStateAtEL(el);
    var InD : bool = false;
    var InSM : bool = false;
    var pspace : PARTIDspaceType = PARTIDspaceFromSS(security);
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(pspace, PIdSpace_NonSecure), not_bool(MPAMisEnabled())) then {
        return(DefaultMPAMinfo(pspace))
    };
    if UsingAArch32() then {
        (validEL_name, mpamEL) = ELFromM32(PSTATE.M)
    } else {
        mpamEL = if $[overloaded { "name" = "==", "is_infix" = true }] eq_any(acctype, AccessType_NV2) then
          EL2
        else
          el;
        validEL_name = true
    };
    $[complete] match acctype {
      AccessType_IFETCH => {
          InD = true
      },
      AccessType_IC => {
          InD = true
      },
      AccessType_SME => {
          InSM = $[overloaded { "name" = "|", "is_infix" = true }] or_bool(__IMPDEF_boolean("Shared SMCU"), __IMPDEF_boolean("MPAMSM_EL1 label precedence"))
      },
      AccessType_ASIMD => {
          InSM = $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveSME(), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.SM, 0b1)), $[overloaded { "name" = "|", "is_infix" = true }] or_bool(__IMPDEF_boolean("Shared SMCU"), __IMPDEF_boolean("MPAMSM_EL1 label precedence")))
      },
      AccessType_SVE => {
          InSM = $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveSME(), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.SM, 0b1)), $[overloaded { "name" = "|", "is_infix" = true }] or_bool(__IMPDEF_boolean("Shared SMCU"), __IMPDEF_boolean("MPAMSM_EL1 label precedence")))
      },
      _ => {
          InD = false
      }
    };
    if not_bool(validEL_name) then {
        return(DefaultMPAMinfo(pspace))
    } else if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveRME(), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_MPAMIDR_EL1_Type_HAS_ALTSP(MPAMIDR_EL1), 0b1)) then {
        pspace = AltPARTIDspace(mpamEL, security, pspace)
    } else ();
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveMPAMv0p1Ext(), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_MPAMIDR_EL1_Type_HAS_FORCE_NS(MPAMIDR_EL1), 0b1)) then {
        if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_MPAM3_EL3_Type_FORCE_NS(MPAM3_EL3_read()), 0b1), $[overloaded { "name" = "==", "is_infix" = true }] eq_any(security, SS_Secure)) then {
            pspace = PIdSpace_NonSecure
        };
        ()
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool(HaveMPAMv0p1Ext(), HaveMPAMv1p1Ext()), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_MPAMIDR_EL1_Type_HAS_SDEFLT(MPAMIDR_EL1), 0b1)) then {
        if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_MPAM3_EL3_Type_SDEFLT(MPAM3_EL3_read()), 0b1), $[overloaded { "name" = "==", "is_infix" = true }] eq_any(security, SS_Secure)) then {
            return(DefaultMPAMinfo(pspace))
        };
        ()
    };
    if not_bool(MPAMisEnabled()) then {
        return(DefaultMPAMinfo(pspace))
    } else {
        return(genMPAM(mpamEL, InD, InSM, pspace))
    }
}

val GenMPAMcurEL : AccessType -> MPAMinfo

$[complete]
function GenMPAMcurEL acctype = {
    return(GenMPAMatEL(acctype, PSTATE.EL))
}

val NewAccDesc : AccessType -> AccessDescriptor

$[complete]
function NewAccDesc acctype = {
    var accdesc : AccessDescriptor = undefined_AccessDescriptor();
    accdesc.acctype = acctype;
    accdesc.el = PSTATE.EL;
    accdesc.ss = SecurityStateAtEL(PSTATE.EL);
    accdesc.acqsc = false;
    accdesc.acqpc = false;
    accdesc.relsc = false;
    accdesc.limitedordered = false;
    accdesc.exclusive = false;
    accdesc.rcw = false;
    accdesc.rcws = false;
    accdesc.atomicop = false;
    accdesc.nontemporal = false;
    accdesc.read = false;
    accdesc.write = false;
    accdesc.pan = false;
    accdesc.nonfault = false;
    accdesc.firstfault = false;
    accdesc.first = false;
    accdesc.contiguous = false;
    accdesc.streamingsve = false;
    accdesc.ls64 = false;
    accdesc.mops = false;
    accdesc.a32lsmd = false;
    accdesc.tagchecked = false;
    accdesc.tagaccess = false;
    accdesc.transactional = false;
    accdesc.mpam = GenMPAMcurEL(acctype);
    return(accdesc)
}

val CreateAccDescGPR : forall ('nontemporal : Bool) ('privileged : Bool) ('tagchecked : Bool).
  (MemOp, bool('nontemporal), bool('privileged), bool('tagchecked)) -> AccessDescriptor

$[complete]
function CreateAccDescGPR (memop, nontemporal, privileged, tagchecked) = {
    var accdesc : AccessDescriptor = NewAccDesc(AccessType_GPR);
    accdesc.el = if not_bool(privileged) then EL0 else PSTATE.EL;
    accdesc.nontemporal = nontemporal;
    accdesc.read = $[overloaded { "name" = "==", "is_infix" = true }] eq_any(memop, MemOp_LOAD);
    accdesc.write = $[overloaded { "name" = "==", "is_infix" = true }] eq_any(memop, MemOp_STORE);
    accdesc.pan = true;
    accdesc.tagchecked = tagchecked;
    accdesc.transactional = $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveTME(), $[overloaded { "name" = ">", "is_infix" = true }] gt_int(TSTATE.depth, 0));
    return(accdesc)
}

val InStreamingMode : unit -> bool

$[complete]
function InStreamingMode () = {
    return($[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveSME(), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.SM, 0b1)))
}

val CreateAccDescASIMD : forall ('nontemporal : Bool) ('tagchecked : Bool).
  (MemOp, bool('nontemporal), bool('tagchecked)) -> AccessDescriptor

$[complete]
function CreateAccDescASIMD (memop, nontemporal, tagchecked) = {
    var accdesc : AccessDescriptor = NewAccDesc(AccessType_ASIMD);
    accdesc.nontemporal = nontemporal;
    accdesc.read = $[overloaded { "name" = "==", "is_infix" = true }] eq_any(memop, MemOp_LOAD);
    accdesc.write = $[overloaded { "name" = "==", "is_infix" = true }] eq_any(memop, MemOp_STORE);
    accdesc.pan = true;
    accdesc.streamingsve = InStreamingMode();
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(accdesc.streamingsve, __IMPDEF_boolean("No tag checking of SIMD&FP loads and stores in Streaming SVE mode")) then {
        accdesc.tagchecked = false
    } else {
        accdesc.tagchecked = tagchecked
    };
    accdesc.transactional = $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveTME(), $[overloaded { "name" = ">", "is_infix" = true }] gt_int(TSTATE.depth, 0));
    return(accdesc)
}

val CreateAccDescGCS : (bitvector(2), MemOp) -> AccessDescriptor

$[complete]
function CreateAccDescGCS (el, memop) = {
    var accdesc : AccessDescriptor = NewAccDesc(AccessType_GCS);
    accdesc.el = el;
    accdesc.read = $[overloaded { "name" = "==", "is_infix" = true }] eq_any(memop, MemOp_LOAD);
    accdesc.write = $[overloaded { "name" = "==", "is_infix" = true }] eq_any(memop, MemOp_STORE);
    return(accdesc)
}

val TranslationRegime : bitvector(2) -> Regime

$[complete]
function TranslationRegime el = {
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL3) then {
        return(if ELUsingAArch32(EL3) then Regime_EL30 else Regime_EL3)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL2) then {
        return(if ELIsInHost(EL2) then Regime_EL20 else Regime_EL2)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL1) then {
        return(Regime_EL10)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(el, EL0) then {
        if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(CurrentSecurityState(), SS_Secure), ELUsingAArch32(EL3)) then {
            return(Regime_EL30)
        } else if ELIsInHost(EL0) then {
            return(Regime_EL20)
        } else {
            return(Regime_EL10)
        }
    } else {
        Unreachable();
        return(undefined_Regime() : Regime)
    }
}

val AlignmentEnforced : unit -> bool

$[complete]
function AlignmentEnforced () = {
    let regime : Regime = TranslationRegime(PSTATE.EL);
    var A : bits(1) = undefined_bitvector(1);
    $[complete] match regime {
      Regime_EL3 => {
          A = _get_SCTLR_EL3_Type_A(SCTLR_EL3)
      },
      Regime_EL30 => {
          A = _get_SCTLR_Type_A(SCTLR_read__2())
      },
      Regime_EL2 => {
          A = if ELUsingAArch32(EL2) then _get_HSCTLR_Type_A(HSCTLR_read()) else
            _get_SCTLR_EL2_Type_A(SCTLR_EL2)
      },
      Regime_EL20 => {
          A = _get_SCTLR_EL2_Type_A(SCTLR_EL2)
      },
      Regime_EL10 => {
          A = if ELUsingAArch32(EL1) then _get_SCTLR_Type_A(SCTLR_read__2())
          else
            _get_SCTLR_EL1_Type_A(SCTLR_EL1)
      },
      _ => {
          Unreachable()
      }
    };
    return($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(A, 0b1))
}

val AdvSIMDExpandImm : (bitvector(1), bitvector(4), bitvector(8)) -> bitvector(64)

$[complete]
function AdvSIMDExpandImm (op, cmode, imm8) = {
    var imm32 : bits(32) = undefined_bitvector(32);
    var imm8a : bits(8) = undefined_bitvector(8);
    var imm8b : bits(8) = undefined_bitvector(8);
    var imm8c : bits(8) = undefined_bitvector(8);
    var imm8d : bits(8) = undefined_bitvector(8);
    var imm8e : bits(8) = undefined_bitvector(8);
    var imm8f : bits(8) = undefined_bitvector(8);
    var imm8g : bits(8) = undefined_bitvector(8);
    var imm8h : bits(8) = undefined_bitvector(8);
    var imm64 : bits(64) = undefined_bitvector(64);
    $[complete] match $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(cmode, 3, 1) {
      0b000 => {
          imm64 = $[overloaded { "name" = "Replicate", "is_infix" = false }] replicate_bits($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(Zeros(24), imm8), 2)
      },
      0b001 => {
          imm64 = $[overloaded { "name" = "Replicate", "is_infix" = false }] replicate_bits($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(Zeros(16), imm8), Zeros(8)), 2)
      },
      0b010 => {
          imm64 = $[overloaded { "name" = "Replicate", "is_infix" = false }] replicate_bits($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(Zeros(8), imm8), Zeros(16)), 2)
      },
      0b011 => {
          imm64 = $[overloaded { "name" = "Replicate", "is_infix" = false }] replicate_bits($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(imm8, Zeros(24)), 2)
      },
      0b100 => {
          imm64 = $[overloaded { "name" = "Replicate", "is_infix" = false }] replicate_bits($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(Zeros(8), imm8), 4)
      },
      0b101 => {
          imm64 = $[overloaded { "name" = "Replicate", "is_infix" = false }] replicate_bits($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(imm8, Zeros(8)), 4)
      },
      0b110 => {
          if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(cmode, 0)], 0b0) then {
              imm64 = $[overloaded { "name" = "Replicate", "is_infix" = false }] replicate_bits($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(Zeros(16), imm8), Ones(8)), 2)
          } else {
              imm64 = $[overloaded { "name" = "Replicate", "is_infix" = false }] replicate_bits($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(Zeros(8), imm8), Ones(16)), 2)
          }
      },
      _ : bitvector(3) => {
          if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(cmode, 0)], 0b0), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(op, 0b0)) then {
              imm64 = $[overloaded { "name" = "Replicate", "is_infix" = false }] replicate_bits(imm8, 8)
          };
          if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(cmode, 0)], 0b0), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(op, 0b1)) then {
              let imm8a : bits(8) = $[overloaded { "name" = "Replicate", "is_infix" = false }] replicate_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(imm8, 7)], 8);
              let imm8b : bits(8) = $[overloaded { "name" = "Replicate", "is_infix" = false }] replicate_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(imm8, 6)], 8);
              let imm8c : bits(8) = $[overloaded { "name" = "Replicate", "is_infix" = false }] replicate_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(imm8, 5)], 8);
              let imm8d : bits(8) = $[overloaded { "name" = "Replicate", "is_infix" = false }] replicate_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(imm8, 4)], 8);
              let imm8e : bits(8) = $[overloaded { "name" = "Replicate", "is_infix" = false }] replicate_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(imm8, 3)], 8);
              let imm8f : bits(8) = $[overloaded { "name" = "Replicate", "is_infix" = false }] replicate_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(imm8, 2)], 8);
              let imm8g : bits(8) = $[overloaded { "name" = "Replicate", "is_infix" = false }] replicate_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(imm8, 1)], 8);
              let imm8h : bits(8) = $[overloaded { "name" = "Replicate", "is_infix" = false }] replicate_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(imm8, 0)], 8);
              imm64 = $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(imm8a, imm8b), imm8c), imm8d), imm8e), imm8f), imm8g), imm8h)
          };
          if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(cmode, 0)], 0b1), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(op, 0b0)) then {
              let imm32 : bits(32) = $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(imm8, 7)], not_vec([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(imm8, 6)])), $[overloaded { "name" = "Replicate", "is_infix" = false }] replicate_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(imm8, 6)], 5)), $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(imm8, 5, 0)), Zeros(19));
              imm64 = $[overloaded { "name" = "Replicate", "is_infix" = false }] replicate_bits(imm32, 2)
          };
          if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(cmode, 0)], 0b1), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(op, 0b1)) then {
              if UsingAArch32() then {
                  ReservedEncoding()
              };
              imm64 = $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(imm8, 7)], not_vec([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(imm8, 6)])), $[overloaded { "name" = "Replicate", "is_infix" = false }] replicate_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(imm8, 6)], 8)), $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(imm8, 5, 0)), Zeros(48))
          };
          ()
      }
    };
    return(imm64)
}

val AddWithCarry : forall ('N : Int), 'N > 0.
  (bitvector('N), bitvector('N), bitvector(1)) -> (bitvector('N), bitvector(4))

$[complete]
function AddWithCarry (x, y, carry_in) = {
    let 'unsigned_sum = $[overloaded { "name" = "+", "is_infix" = true }] add_atom($[overloaded { "name" = "+", "is_infix" = true }] add_atom($[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(x), $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(y)), $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(carry_in));
    let 'signed_sum = $[overloaded { "name" = "+", "is_infix" = true }] add_atom($[overloaded { "name" = "+", "is_infix" = true }] add_atom($[overloaded { "name" = "SInt", "is_infix" = false }] SInt0(x), $[overloaded { "name" = "SInt", "is_infix" = false }] SInt0(y)), $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(carry_in));
    let result : bits('N) = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] integer_subrange(unsigned_sum, $[overloaded { "name" = "-", "is_infix" = true }] sub_atom($[overloaded { "name" = "__size", "is_infix" = false }] bitvector_length(y), 1), 0);
    let n : bits(1) = [$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(result, $[overloaded { "name" = "-", "is_infix" = true }] sub_atom($[overloaded { "name" = "__size", "is_infix" = false }] bitvector_length(y), 1))];
    let z : bits(1) = if IsZero(result) then 0b1 else 0b0;
    let c : bits(1) = if $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(result), unsigned_sum) then
      0b0
    else
      0b1;
    let v : bits(1) = if $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "SInt", "is_infix" = false }] SInt0(result), signed_sum) then
      0b0
    else
      0b1;
    return((result, $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(n, z), c), v)))
}

val HaveMTE2Ext : unit -> bool

$[complete]
function HaveMTE2Ext () = {
    return(IsFeatureImplemented(FEAT_MTE2))
}

val AArch64_Abort : (bitvector(64), FaultRecord) -> unit

$[complete]
$[spliced]
function AArch64_Abort (vaddress, fault) = throw(Error_ImplementationDefined("bridge-cut AArch64_Abort"))

val GPCNoFault : unit -> GPCFRecord

$[complete]
function GPCNoFault () = {
    var result : GPCFRecord = undefined_GPCFRecord();
    result.gpf = GPCF_None;
    return(result)
}

val NoFault : unit -> FaultRecord

$[complete]
function NoFault () = {
    var fault : FaultRecord = undefined_FaultRecord();
    fault.statuscode = Fault_None;
    fault.access = __UNKNOWN_AccessDescriptor();
    fault.secondstage = false;
    fault.s2fs1walk = false;
    fault.dirtybit = false;
    fault.overlay = false;
    fault.toplevel = false;
    fault.assuredonly = false;
    fault.s1tagnotdata = false;
    fault.tagaccess = false;
    fault.gpcfs2walk = false;
    fault.gpcf = GPCNoFault();
    return(fault)
}

val HandleExternalReadAbort : forall ('size : Int).
  (PhysMemRetStatus, AddressDescriptor, int('size), AccessDescriptor) -> unit

$[complete]
$[spliced]
function HandleExternalReadAbort (memstatus, memaddrdesc, size, accdesc) = throw(Error_ImplementationDefined("bridge-cut HandleExternalReadAbort"))

val HandleExternalWriteAbort : forall ('size : Int).
  (PhysMemRetStatus, AddressDescriptor, int('size), AccessDescriptor) -> unit

$[complete]
$[spliced]
function HandleExternalWriteAbort (memstatus, memaddrdesc, size, accdesc) = throw(Error_ImplementationDefined("bridge-cut HandleExternalWriteAbort"))

val HaveSMEFullA64 : unit -> bool

$[complete]
function HaveSMEFullA64 () = {
    return(IsFeatureImplemented(FEAT_SME_FA64))
}

val IsFullA64Enabled : unit -> bool

$[complete]
function IsFullA64Enabled () = {
    if not_bool(HaveSMEFullA64()) then {
        return(false)
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL0), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL1)), not_bool(IsInHost())) then {
        if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_SMCR_EL1_Type_FA64(SMCR_EL1), 0b0) then {
            return(false)
        };
        ()
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL0), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL1), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL2))), EL2Enabled()) then {
        if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_SMCR_EL2_Type_FA64(SMCR_EL2), 0b0) then {
            return(false)
        };
        ()
    };
    if HaveEL(EL3) then {
        if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_SMCR_EL3_Type_FA64(SMCR_EL3), 0b0) then {
            return(false)
        };
        ()
    };
    return(true)
}

val IsFault : AddressDescriptor -> bool

$[complete]
function IsFault addrdesc = {
    return($[overloaded { "name" = "!=", "is_infix" = true }] neq_any(addrdesc.fault.statuscode, Fault_None))
}

val IsFault__2 : PhysMemRetStatus -> bool

$[complete]
function IsFault__2 retstatus = {
    return($[overloaded { "name" = "!=", "is_infix" = true }] neq_any(retstatus.statuscode, Fault_None))
}

val HaveLSE2Ext : unit -> bool

$[complete]
function HaveLSE2Ext () = {
    return(IsFeatureImplemented(FEAT_LSE2))
}

val HaveLRCPC3Ext : unit -> bool

$[complete]
function HaveLRCPC3Ext () = {
    return(IsFeatureImplemented(FEAT_LRCPC3))
}

val ConstrainUnpredictable : Unpredictable -> Constraint

$[complete]
function ConstrainUnpredictable which = {
    return(__UNKNOWN_Constraint())
}

val CreatePhysMemRetStatus : Fault -> PhysMemRetStatus

$[complete]
function CreatePhysMemRetStatus fault = struct PhysMemRetStatus { statuscode = fault, extflag = 0b0, merrorstate = ErrorState_Uncategorized, store64bstatus = Zeros(64) }

val undefined_GICC_CTLR_Type : unit -> GICC_CTLR_Type

$[complete]
function undefined_GICC_CTLR_Type () = struct GICC_CTLR_Type { bits = undefined_bitvector(32) }

register GICC_CTLR : GICC_CTLR_Type

let GIC_PENDING_NONE : bits(32) = 0x0000_03FF

val __GIC_InterruptID : InterruptID -> bitvector(32)

$[complete]
function __GIC_InterruptID intid = {
    let PPI_OFFSET = 16;
    $[complete] match intid {
      InterruptID_CNTP => $[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(0x0000_000D, PPI_OFFSET),
      InterruptID_CNTHP => $[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(0x0000_000A, PPI_OFFSET),
      InterruptID_CNTV => $[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(0x0000_000B, PPI_OFFSET),
      _ => GIC_PENDING_NONE
    }
}

val __GIC_AcknowledgeInterrupt : unit -> bitvector(32)

$[complete]
function __GIC_AcknowledgeInterrupt () : unit = {
    $[complete] match __GIC_Pending {
      Some(intid) => {
          __GIC_Pending = None();
          __GIC_Active = Some(intid);
          __GIC_InterruptID(intid)
      },
      None(()) => GIC_PENDING_NONE
    }
}

union arm_acc_type = {
  SAcc_ASIMD : bool,
  SAcc_SVE : bool,
  SAcc_SME : bool,
  SAcc_IC : unit,
  SAcc_DC : unit,
  SAcc_DCZero : unit,
  SAcc_AT : unit,
  SAcc_NV2 : unit,
  SAcc_SPE : unit,
  SAcc_GCS : unit,
  SAcc_GPTW : unit
}

val AccessDescriptor_to_Access_kind : AccessDescriptor -> Access_kind(arm_acc_type)

$[complete]
function AccessDescriptor_to_Access_kind accdesc : AccessDescriptor = {
    $[complete] match accdesc.acctype {
      AccessType_IFETCH => AK_ifetch(),
      AccessType_GPR => let variety =
        if accdesc.exclusive then AV_exclusive else
          if accdesc.atomicop then AV_atomic_rmw else AV_plain
      in
      let strength =
        if accdesc.acqpc then AS_acq_rcpc else
          if $[overloaded { "name" = "|", "is_infix" = true }] or_bool(accdesc.acqsc, accdesc.relsc) then
            AS_rel_or_acq
          else
            AS_normal
      in
        AK_explicit(struct Explicit_access_kind { variety = variety, strength = strength }),
      AccessType_TTW => AK_ttw(),
      AccessType_ASIMD => AK_arch(SAcc_ASIMD(accdesc.streamingsve)),
      AccessType_SVE => AK_arch(SAcc_SVE(accdesc.streamingsve)),
      AccessType_SME => AK_arch(SAcc_SME(accdesc.streamingsve)),
      AccessType_IC => AK_arch(SAcc_IC()),
      AccessType_DC => AK_arch(SAcc_DC()),
      AccessType_DCZero => AK_arch(SAcc_DCZero()),
      AccessType_AT => AK_arch(SAcc_AT()),
      AccessType_NV2 => AK_arch(SAcc_NV2()),
      AccessType_SPE => AK_arch(SAcc_SPE()),
      AccessType_GCS => AK_arch(SAcc_GCS()),
      AccessType_GPTW => AK_arch(SAcc_GPTW())
    }
}

val read_request : forall ('n : Int), 'n > 0.
  (AccessDescriptor, option(TranslationInfo), int('n), bitvector(64), bitvector(56)) -> Mem_read_request('n, 64, bitvector(56), option(TranslationInfo), arm_acc_type)

$[complete]
function read_request (accdesc, ti, size, va, pa) = struct Mem_read_request { access_kind = AccessDescriptor_to_Access_kind(accdesc), va = Some(va), pa = pa, translation = ti, size = size, tag = false }

val pa_bits : bitvector(56) -> bitvector(64)

$[complete]
function pa_bits bv = sail_zero_extend(bv, 64)

val sail_mem_read : forall ('n : Int) ('vasize : Int), ('n > 0 & 'vasize > 0).
  Mem_read_request('n, 'vasize, bitvector(56), option(TranslationInfo), arm_acc_type) -> result((bitvector(8 * 'n), option(bool)), Fault)

$[complete]
function sail_mem_read request = {
    let pa = pa_bits(request.pa);
    let pa = if $[overloaded { "name" = "|", "is_infix" = true }] or_bool(mem_read_request_is_ifetch(request), __monomorphize_reads) then
      __monomorphize(pa)
    else
      pa;
    let tag : option(bool) = if request.tag then {
        if $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "length", "is_infix" = false }] bitvector_length(pa), 32) then {
            Some(read_tag#(32, pa))
        } else {
            Some(read_tag#(64, pa))
        }
    } else {
        None()
    };
    if mem_read_request_is_exclusive(request) then {
        if $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "length", "is_infix" = false }] bitvector_length(pa), 32) then {
            Ok((read_mem_exclusive#(request, 32, pa, request.size), tag))
        } else {
            Ok((read_mem_exclusive#(request, 64, pa, request.size), tag))
        }
    } else if mem_read_request_is_ifetch(request) then {
        if $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "length", "is_infix" = false }] bitvector_length(pa), 32) then {
            Ok((read_mem_ifetch#(request, 32, pa, request.size), tag))
        } else {
            Ok((read_mem_ifetch#(request, 64, pa, request.size), tag))
        }
    } else {
        if $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "length", "is_infix" = false }] bitvector_length(pa), 32) then {
            Ok((read_mem#(request, 32, pa, request.size), tag))
        } else {
            Ok((read_mem#(request, 64, pa, request.size), tag))
        }
    }
}

let GIC_BASE = 0x2C00

val gic_read_ram : bitvector(16) -> bitvector(32)

$[complete]
function gic_read_ram offset : bits(16) = {
    let accdesc = CreateAccDescGPR(MemOp_LOAD, false, true, false);
    let pa = $[overloaded { "name" = "ZeroExtend", "is_infix" = false }] ZeroExtend0($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(GIC_BASE, offset), 56);
    $[complete] match sail_mem_read(read_request(accdesc, None(), 4, $[overloaded { "name" = "ZeroExtend", "is_infix" = false }] ZeroExtend0(pa, 64), pa)) {
      Ok((value, _)) => value,
      Err(_) => {
          assert(false, "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/devices.sail:134.18-134.19");
          exit(())
      }
    }
}

let __GICC_IIDR = 0x0002_043B

let __GICD_TYPER = $[overloaded { "name" = "vector_update_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = ["[", 0, " with ", 10, " .. ", 10, " = ", 0, "]"] }] update_subrange_bits($[overloaded { "name" = "vector_update_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = ["[", 0, " with ", 10, " .. ", 10, " = ", 0, "]"] }] update_subrange_bits(Zeros(32), 10, 10, 0b1), 4, 0, 0b00111)

val __ReadGIC : bitvector(16) -> bitvector(32)

$[complete]
function __ReadGIC offset = {
    $[complete] match offset {
      0x1004 => __GICD_TYPER,
      0x1800 => 0xFFFFFFFF,
      0x1C04 => {
          prerr_bits("[GIC] Read 1C04: ", gic_read_ram(0x1C04));
          gic_read_ram(0x1C04)
      },
      0x2000 => {
          prerr_bits("[GIC] Read GICC_CTLR ", GICC_CTLR.bits);
          GICC_CTLR.bits
      },
      0x200C => {
          let intid : bits(32) = __GIC_AcknowledgeInterrupt();
          prerr_bits("[GIC] Acknowledged interrupt ", intid);
          intid
      },
      0x20FC => __GICC_IIDR,
      _ => {
          prerr_bits("[GIC] Read offset: ", offset);
          Zeros(32)
      }
    }
}

val __ReadUART : forall ('n : Int), 'n > 0.
  (bitvector(16), int('n)) -> bitvector(8 * 'n)

$[complete]
function __ReadUART (offset, n) = {
    $[complete] match offset {
      _ => {
          prerr_bits("[UART] Unknown read offset: ", offset);
          Zeros($[overloaded { "name" = "*", "is_infix" = true }] mult_atom(8, n))
      }
    }
}

let UART_BASE = 0x3C00

val PhysMemRead : forall ('size : Int), 'size > 0.
  (AddressDescriptor, int('size), AccessDescriptor, option(TranslationInfo)) -> (PhysMemRetStatus, bitvector(8 * 'size))

$[complete]
function PhysMemRead (desc, size, accdesc, translation_info) = {
    let paddress = desc.paddress.address;
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = ">=", "is_infix" = true }] gteq_int(size, 4), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(paddress, $[overloaded { "name" = "-", "is_infix" = true }] sub_atom($[overloaded { "name" = "length", "is_infix" = false }] bitvector_length(paddress), 1), 16), $[overloaded { "name" = "ZeroExtend", "is_infix" = false }] ZeroExtend1(add_atom(sub_atom(sub_atom(56, 1), 16), 1), GIC_BASE))) then {
        (CreatePhysMemRetStatus(Fault_None), $[overloaded { "name" = "ZeroExtend", "is_infix" = false }] ZeroExtend0(__ReadGIC($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(paddress, 15, 0)), $[overloaded { "name" = "*", "is_infix" = true }] mult_atom(8, size)))
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(paddress, $[overloaded { "name" = "-", "is_infix" = true }] sub_atom($[overloaded { "name" = "length", "is_infix" = false }] bitvector_length(paddress), 1), 16), $[overloaded { "name" = "ZeroExtend", "is_infix" = false }] ZeroExtend1(add_atom(sub_atom(sub_atom(56, 1), 16), 1), UART_BASE)) then {
        (CreatePhysMemRetStatus(Fault_None), __ReadUART($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(paddress, 15, 0), size))
    } else {
        $[complete] match sail_mem_read(read_request(accdesc, translation_info, size, desc.vaddress, desc.paddress.address)) {
          Ok((value, _)) => (CreatePhysMemRetStatus(Fault_None), value),
          Err(statuscode) => (CreatePhysMemRetStatus(statuscode), sail_zeros($[overloaded { "name" = "*", "is_infix" = true }] mult_atom(8, size)))
        }
    }
}

val CreateAddressDescriptor : (bitvector(64), FullAddress, MemoryAttributes) -> AddressDescriptor

$[complete]
function CreateAddressDescriptor (va, pa, memattrs) = {
    var addrdesc : AddressDescriptor = undefined_AddressDescriptor();
    addrdesc.paddress = pa;
    addrdesc.vaddress = va;
    addrdesc.memattrs = memattrs;
    addrdesc.fault = NoFault();
    addrdesc.s1assured = false;
    return(addrdesc)
}

val AlignmentFault : AccessDescriptor -> FaultRecord

$[complete]
function AlignmentFault accdesc = {
    var fault : FaultRecord = undefined_FaultRecord();
    fault.statuscode = Fault_Alignment;
    fault.access = accdesc;
    fault.secondstage = false;
    fault.s2fs1walk = false;
    fault.write = $[overloaded { "name" = "&", "is_infix" = true }] and_bool(not_bool(accdesc.read), accdesc.write);
    fault.gpcfs2walk = false;
    fault.gpcf = GPCNoFault();
    return(fault)
}

val AuthIA : forall ('is_combined : Bool).
  (bitvector(64), bitvector(64), bool('is_combined)) -> bitvector(64)

$[complete]
$[spliced]
function AuthIA (x, y, is_combined) = throw(Error_ImplementationDefined("bridge-cut AuthIA"))

val AuthIB : forall ('is_combined : Bool).
  (bitvector(64), bitvector(64), bool('is_combined)) -> bitvector(64)

$[complete]
$[spliced]
function AuthIB (x, y, is_combined) = throw(Error_ImplementationDefined("bridge-cut AuthIB"))

val X_read : forall ('n : Int) ('width : Int), 'width in {8, 16, 32, 64}.
  (int('n), int('width)) -> bitvector('width)

$[complete]
function X_read (n, width) = {
    assert($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = ">=", "is_infix" = true }] gteq_int(n, 0), $[overloaded { "name" = "<=", "is_infix" = true }] lteq_int(n, 31)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:22319.27-22319.28");
    assert($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(width, 8), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(width, 16), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(width, 32), $[overloaded { "name" = "==", "is_infix" = true }] eq_int(width, 64)))), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:22320.63-22320.64");
    if $[overloaded { "name" = "!=", "is_infix" = true }] neq_int(n, 31) then {
        return($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits($[overloaded { "name" = "_R", "is_infix" = false }] get_R(n), $[overloaded { "name" = "-", "is_infix" = true }] sub_atom(width, 1), 0))
    } else {
        return(Zeros(width))
    }
}

val V_read : forall ('n : Int) ('width : Int), 'width in {8, 16, 32, 64, 128}.
  (int('n), int('width)) -> bitvector('width)

$[complete]
function V_read (n, width) = {
    assert($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = ">=", "is_infix" = true }] gteq_int(n, 0), $[overloaded { "name" = "<=", "is_infix" = true }] lteq_int(n, 31)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:22333.27-22333.28");
    assert($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(width, 8), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(width, 16), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(width, 32), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(width, 64), $[overloaded { "name" = "==", "is_infix" = true }] eq_int(width, 128))))), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:22334.78-22334.79");
    return($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits($[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] plain_vector_access(_Z, n), $[overloaded { "name" = "-", "is_infix" = true }] sub_atom(width, 1), 0))
}

val AllInAlignedQuantity : forall ('alignment : Int) ('size : Int).
  (bitvector(64), int('size), int('alignment)) -> bool

$[complete]
function AllInAlignedQuantity (address, size, alignment) = {
    assert($[overloaded { "name" = "<=", "is_infix" = true }] lteq_int(size, alignment), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:22735.28-22735.29");
    return($[overloaded { "name" = "==", "is_infix" = true }] eq_bits($[overloaded { "name" = "Align", "is_infix" = false }] Align_bits($[overloaded { "name" = "-", "is_infix" = true }] sub_bits_int($[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(address, size), 1), alignment), $[overloaded { "name" = "Align", "is_infix" = false }] Align_bits(address, alignment)))
}

val AArch64_SPAlignmentFault : unit -> unit

$[complete]
$[spliced]
function AArch64_SPAlignmentFault () = throw(Error_ImplementationDefined("bridge-cut AArch64_SPAlignmentFault"))

val SP_read : unit -> bitvector(64)

$[complete]
function SP_read () = {
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.SP, 0b0) then {
        return(SP_EL0)
    } else {
        $[complete] match PSTATE.EL {
          ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL0) => {
              return(SP_EL0)
          },
          ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL1) => {
              return(SP_EL1)
          },
          ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL2) => {
              return(SP_EL2)
          },
          ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL3) => {
              return(SP_EL3)
          },
          _ => {
              return(undefined_bitvector(64) : bits(64))
          }
        }
    }
}

val CheckSPAlignment : unit -> unit

$[complete]
function CheckSPAlignment () = {
    let sp : bits(64) = SP_read();
    var stack_align_check : bool = undefined_bool();
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL0) then {
        stack_align_check = $[overloaded { "name" = "!=", "is_infix" = true }] neq_bits(_get_SCTLRType_SA0(SCTLR_read__1()), 0b0)
    } else {
        stack_align_check = $[overloaded { "name" = "!=", "is_infix" = true }] neq_bits(_get_SCTLRType_SA(SCTLR_read__1()), 0b0)
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(stack_align_check, $[overloaded { "name" = "!=", "is_infix" = true }] neq_bits(sp, $[overloaded { "name" = "Align", "is_infix" = false }] Align_bits(sp, 16))) then {
        AArch64_SPAlignmentFault()
    };
    return()
}

val AArch64_UnalignedAccessFaults : forall ('size : Int).
  (AccessDescriptor, bitvector(64), int('size)) -> bool

$[complete]
function AArch64_UnalignedAccessFaults (accdesc, address, size) = {
    if AlignmentEnforced() then {
        return(true)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_any(accdesc.acctype, AccessType_GCS) then {
        return(true)
    } else if accdesc.rcw then {
        return(true)
    } else if accdesc.ls64 then {
        return(true)
    } else if $[overloaded { "name" = "|", "is_infix" = true }] or_bool(accdesc.exclusive, accdesc.atomicop) then {
        return($[overloaded { "name" = "|", "is_infix" = true }] or_bool(not_bool(HaveLSE2Ext()), not_bool(AllInAlignedQuantity(address, size, 16))))
    } else if $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool(accdesc.acqsc, accdesc.acqpc), accdesc.relsc) then {
        return($[overloaded { "name" = "|", "is_infix" = true }] or_bool(not_bool(HaveLSE2Ext()), $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_SCTLRType_nAA(SCTLR_read__1()), 0b0), not_bool(AllInAlignedQuantity(address, size, 16)))))
    } else {
        return(false)
    }
}

val AArch64_AccessIsTagChecked : (bitvector(64), AccessDescriptor) -> bool

$[complete]
$[spliced]
function AArch64_AccessIsTagChecked (vaddr, accdesc) = throw(Error_ImplementationDefined("bridge-cut AArch64_AccessIsTagChecked"))

val AArch64_CheckTag : (AddressDescriptor, AccessDescriptor, bitvector(4)) -> bool

$[complete]
$[spliced]
function AArch64_CheckTag (memaddrdesc, accdesc, ptag) = throw(Error_ImplementationDefined("bridge-cut AArch64_CheckTag"))

val AArch64_PhysicalTag : bitvector(64) -> bitvector(4)

$[complete]
$[spliced]
function AArch64_PhysicalTag vaddr = throw(Error_ImplementationDefined("bridge-cut AArch64_PhysicalTag"))

val AArch64_TagCheckFault : (bitvector(64), AccessDescriptor) -> unit

$[complete]
$[spliced]
function AArch64_TagCheckFault (vaddress, accdesc) = throw(Error_ImplementationDefined("bridge-cut AArch64_TagCheckFault"))

val __GIC_ClearActiveInterrupt : bitvector(32) -> unit

$[complete]
function __GIC_ClearActiveInterrupt intid : bits(32) = {
    $[complete] match __GIC_Active {
      Some(active_intid) if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(__GIC_InterruptID(active_intid), intid) => {
          __GIC_Active = None()
      },
      _ => ()
    }
}

val gic_readonly : bitvector(16) -> unit

$[complete]
function gic_readonly offset : bits(16) = {
    prerr_bits("[GIC] Write to RO offset: ", offset)
}

val __WriteGIC : (bitvector(16), bitvector(32)) -> unit

$[complete]
function __WriteGIC (offset, data) = {
    $[complete] match offset {
      0x1004 => gic_readonly(offset),
      0x1100 => {
          prerr_bits("[GIC] Registering interrupts ", data);
          let intID = HighestSetBit(data);
          prerr_int("[GIC] Registering interrupt ", intID)
      },
      0x1800 => gic_readonly(offset),
      0x2000 => {
          prerr_bits("[GIC] GICC_CTLR = ", data);
          GICC_CTLR.bits = data
      },
      0x200C => gic_readonly(offset),
      0x20FC => gic_readonly(offset),
      0x2010 => {
          prerr_bits("[GIC] End of interrupt = ", data);
          __GIC_ClearActiveInterrupt(data)
      },
      0x3000 => {
          prerr_bits("[GIC] Deactivating interrupt ", data);
          __GIC_ClearActiveInterrupt(data)
      },
      _ => {
          prerr_bits("[GIC] Unknown write offset: ", offset);
          prerr_bits("[GIC] Unknown write data: ", data)
      }
    }
}

val __WriteUART : forall ('n : Int), 'n > 0.
  (bitvector(16), int('n), bitvector(8 * 'n)) -> unit

$[complete]
function __WriteUART (offset, n, data) = {
    $[complete] match offset {
      0x0000 => {
          putchar($[overloaded { "name" = "UInt", "is_infix" = false }] UInt0($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(data, 7, 0)))
      },
      _ => {
          prerr_bits("[UART] Unknown write offset: ", offset);
          prerr_bits("[UART] Unknown write data: ", data)
      }
    }
}

val sail_mem_write : forall ('n : Int) ('vasize : Int), ('n > 0 & 'vasize > 0).
  Mem_write_request('n, 'vasize, bitvector(56), option(TranslationInfo), arm_acc_type) -> result(option(bool), Fault)

$[complete]
function sail_mem_write request = {
    let pa = pa_bits(request.pa);
    let pa = if __monomorphize_writes then __monomorphize(pa) else pa;
    let b : bool = $[complete] match request.value {
      Some(value) => if mem_write_request_is_exclusive(request) then {
          if $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "length", "is_infix" = false }] bitvector_length(pa), 32) then {
              write_mem_exclusive#(request, 32, pa, request.size, value)
          } else {
              write_mem_exclusive#(request, 64, pa, request.size, value)
          }
      } else {
          if $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "length", "is_infix" = false }] bitvector_length(pa), 32) then {
              write_mem#(request, 32, pa, request.size, value)
          } else {
              write_mem#(request, 64, pa, request.size, value)
          }
      },
      None(()) => true
    };
    $[complete] match request.tag {
      Some(tag) => if $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "length", "is_infix" = false }] bitvector_length(pa), 32) then {
          write_tag#(32, pa, tag)
      } else {
          write_tag#(64, pa, tag)
      },
      None(()) => ()
    };
    Ok(Some(b))
}

val write_request : forall ('n : Int), 'n > 0.
  (AccessDescriptor, option(TranslationInfo), int('n), bitvector(64), bitvector(56), bitvector(8 * 'n)) -> Mem_write_request('n, 64, bitvector(56), option(TranslationInfo), arm_acc_type)

$[complete]
function write_request (accdesc, ti, size, va, pa, value) = struct Mem_write_request { access_kind = AccessDescriptor_to_Access_kind(accdesc), va = Some(va), pa = pa, translation = ti, size = size, value = Some(value), tag = None() }

val PhysMemWrite : forall ('size : Int), 'size > 0.
  (AddressDescriptor, int('size), AccessDescriptor, option(TranslationInfo), bitvector(8 * 'size)) -> PhysMemRetStatus

$[complete]
function PhysMemWrite (desc, size, accdesc, translation_info, data) = {
    let paddress = desc.paddress.address;
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(size, 4), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(paddress, $[overloaded { "name" = "-", "is_infix" = true }] sub_atom($[overloaded { "name" = "length", "is_infix" = false }] bitvector_length(paddress), 1), 16), $[overloaded { "name" = "ZeroExtend", "is_infix" = false }] ZeroExtend1(add_atom(sub_atom(sub_atom(56, 1), 16), 1), GIC_BASE))) then {
        __WriteGIC($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(paddress, 15, 0), data);
        CreatePhysMemRetStatus(Fault_None)
    } else if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(paddress, $[overloaded { "name" = "-", "is_infix" = true }] sub_atom($[overloaded { "name" = "length", "is_infix" = false }] bitvector_length(paddress), 1), 16), $[overloaded { "name" = "ZeroExtend", "is_infix" = false }] ZeroExtend1(add_atom(sub_atom(sub_atom(56, 1), 16), 1), UART_BASE)) then {
        __WriteUART($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(paddress, 15, 0), size, data);
        CreatePhysMemRetStatus(Fault_None)
    } else {
        if $[overloaded { "name" = ">", "is_infix" = true }] gt_int(size, 0) then {
            $[complete] match sail_mem_write(write_request(accdesc, translation_info, size, desc.vaddress, desc.paddress.address, data)) {
              Ok(_) => CreatePhysMemRetStatus(Fault_None),
              Err(statuscode) => CreatePhysMemRetStatus(statuscode)
            }
        } else {
            CreatePhysMemRetStatus(Fault_None)
        }
    }
}

val AArch64_TranslateAddress : forall ('aligned : Bool) ('size : Int).
  (bitvector(64), AccessDescriptor, bool('aligned), int('size)) -> AddressDescriptor

$[complete]
$[spliced]
function AArch64_TranslateAddress (va, accdesc, aligned, size) = {
    var wb : MemAttrHints = undefined_MemAttrHints();
    wb.attrs = MemAttr_WB;
    wb.hints = MemHint_RWA;
    wb.transient = false;
    var memattrs : MemoryAttributes = undefined_MemoryAttributes();
    memattrs.memtype = MemType_Normal;
    memattrs.inner = wb;
    memattrs.outer = wb;
    memattrs.shareability = Shareability_ISH;
    memattrs.tags = MemTag_Untagged;
    memattrs.notagaccess = false;
    memattrs.xs = 0b0;
    var pa : FullAddress = undefined_FullAddress();
    pa.paspace = PAS_NonSecure;
    pa.address = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] subrange_bits(va, 55, 0);
    return(CreateAddressDescriptor(va, pa, memattrs))
}

val MemHasTransactionalAccess : MemoryAttributes -> bool

$[complete]
function MemHasTransactionalAccess memattrs = {
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(memattrs.shareability, Shareability_ISH), $[overloaded { "name" = "==", "is_infix" = true }] eq_any(memattrs.shareability, Shareability_OSH)), $[overloaded { "name" = "==", "is_infix" = true }] eq_any(memattrs.memtype, MemType_Normal)), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(memattrs.inner.attrs, MemAttr_WB)), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(memattrs.inner.hints, MemHint_RWA)), $[overloaded { "name" = "==", "is_infix" = true }] eq_bool(memattrs.inner.transient, false)), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(memattrs.outer.hints, MemHint_RWA)), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(memattrs.outer.attrs, MemAttr_WB)), $[overloaded { "name" = "==", "is_infix" = true }] eq_bool(memattrs.outer.transient, false)) then {
        return(true)
    } else {
        return(__IMPDEF_boolean("Memory Region does not support Transactional access"))
    }
}

val SPESampleLoadStore : forall ('is_load : Bool).
  (bool('is_load), AccessDescriptor, AddressDescriptor) -> unit

$[complete]
$[spliced]
function SPESampleLoadStore (is_load, accdesc, addrdesc) = throw(Error_ImplementationDefined("bridge-cut SPESampleLoadStore"))

val AArch64_MemSingle_read__1 : forall ('aligned : Bool) ('ispair : Bool) ('size : Int), 'size in {1, 2, 4, 8, 16}.
  (bitvector(64), int('size), AccessDescriptor, bool('aligned), bool('ispair)) -> bitvector('size * 8)

$[complete]
function AArch64_MemSingle_read__1 (address, size, accdesc_in, aligned, ispair) = {
    assert($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(size, 1), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(size, 2), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(size, 4), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(size, 8), $[overloaded { "name" = "==", "is_infix" = true }] eq_int(size, 16))))), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:27977.69-27977.70");
    var value_name : bits('size * 8) = undefined_bitvector(mult_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 8));
    var accdesc : AccessDescriptor = accdesc_in;
    if HaveLSE2Ext() then {
        assert(AllInAlignedQuantity(address, size, 16), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:27981.54-27981.55")
    } else {
        assert(IsAligned__1(address, size), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:27983.42-27983.43")
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveMTE2Ext(), accdesc.tagchecked) then {
        accdesc.tagchecked = AArch64_AccessIsTagChecked(address, accdesc)
    };
    var memaddrdesc : AddressDescriptor = AArch64_TranslateAddress(address, accdesc, aligned, size);
    if IsFault(memaddrdesc) then {
        AArch64_Abort(address, memaddrdesc.fault)
    };
    if HaveTME() then {
        if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(accdesc.transactional, not_bool(MemHasTransactionalAccess(memaddrdesc.memattrs))) then {
            FailTransaction(TMFailure_IMP, false)
        };
        ()
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveMTE2Ext(), accdesc.tagchecked) then {
        let ptag : bits(4) = AArch64_PhysicalTag(address);
        if not_bool(AArch64_CheckTag(memaddrdesc, accdesc, ptag)) then {
            AArch64_TagCheckFault(address, accdesc)
        };
        ()
    };
    if SPESampleInFlight then {
        let is_load : bool = true;
        SPESampleLoadStore(is_load, accdesc, memaddrdesc)
    };
    var atomic : bool = undefined_bool();
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(memaddrdesc.memattrs.memtype, MemType_Normal), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(memaddrdesc.memattrs.inner.attrs, MemAttr_WB)), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(memaddrdesc.memattrs.outer.attrs, MemAttr_WB)) then {
        atomic = true
    } else if $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool(accdesc.exclusive, accdesc.atomicop), accdesc.acqsc), accdesc.acqpc), accdesc.relsc) then {
        if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(not_bool(aligned), not_bool(ConstrainUnpredictableBool(Unpredictable_MISALIGNEDATOMIC))) then {
            AArch64_Abort(address, AlignmentFault(accdesc))
        } else {
            atomic = true
        }
    } else if aligned then {
        atomic = not_bool(ispair)
    } else {
        atomic = __IMPDEF_boolean("FEAT_LSE2: access is atomic")
    };
    var memstatus : PhysMemRetStatus = undefined_PhysMemRetStatus();
    if atomic then {
        (memstatus, value_name) = PhysMemRead(memaddrdesc, size, accdesc, None());
        if IsFault__2(memstatus) then {
            HandleExternalReadAbort(memstatus, memaddrdesc, size, accdesc)
        };
        ()
    } else if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(aligned, ispair) then {
        assert($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(size, 8), $[overloaded { "name" = "==", "is_infix" = true }] eq_int(size, 16)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28031.37-28031.38");
        let 'halfsize = $[overloaded { "name" = "DIV", "is_infix" = false }] ediv_nat(size, 2);
        var highhalf : bits('halfsize * 8) = undefined_bitvector(mult_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 8));
        var lowhalf : bits('halfsize * 8) = undefined_bitvector(mult_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 8));
        (memstatus, lowhalf) = PhysMemRead(memaddrdesc, halfsize, accdesc, None());
        if IsFault__2(memstatus) then {
            HandleExternalReadAbort(memstatus, memaddrdesc, halfsize, accdesc)
        };
        memaddrdesc.paddress.address = $[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(memaddrdesc.paddress.address, halfsize);
        (memstatus, highhalf) = PhysMemRead(memaddrdesc, halfsize, accdesc, None());
        if IsFault__2(memstatus) then {
            HandleExternalReadAbort(memstatus, memaddrdesc, halfsize, accdesc)
        };
        value_name = $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(highhalf, lowhalf)
    } else {
        foreach (i
        from 0
        to $[overloaded { "name" = "-", "is_infix" = true }] sub_atom(size, 1)
        by 1
        in inc) {
            (memstatus, value_name[$[overloaded { "name" = "+", "is_infix" = true }] add_atom($[overloaded { "name" = "*", "is_infix" = true }] mult_atom(8, i), 7) .. $[overloaded { "name" = "*", "is_infix" = true }] mult_atom(8, i)]) = PhysMemRead(memaddrdesc, 1, accdesc, None());
            if IsFault__2(memstatus) then {
                HandleExternalReadAbort(memstatus, memaddrdesc, 1, accdesc)
            };
            memaddrdesc.paddress.address = $[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(memaddrdesc.paddress.address, 1)
        }
    };
    return(value_name)
}

val AArch64_MemSingle_read : forall ('aligned : Bool) ('size : Int), 'size in {1, 2, 4, 8, 16}.
  (bitvector(64), int('size), AccessDescriptor, bool('aligned)) -> bitvector('size * 8)

$[complete]
function AArch64_MemSingle_read (address, size, accdesc, aligned) = {
    let ispair : bool = false;
    return(AArch64_MemSingle_read__1(address, size, accdesc, aligned, ispair))
}

val ClearExclusiveByAddress : forall ('processorid : Int) ('size : Int).
  (FullAddress, int('processorid), int('size)) -> unit

$[complete]
function ClearExclusiveByAddress (paddress, processorid, size) = {
    return()
}

val AArch64_MemSingle_set__1 : forall ('aligned : Bool) ('ispair : Bool) ('size : Int), 'size in {1, 2, 4, 8, 16}.
  (bitvector(64), int('size), AccessDescriptor, bool('aligned), bool('ispair), bitvector('size * 8)) -> unit

$[complete]
function AArch64_MemSingle_set__1 (address, size, accdesc_in, aligned, ispair, value_name) = {
    assert($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(size, 1), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(size, 2), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(size, 4), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(size, 8), $[overloaded { "name" = "==", "is_infix" = true }] eq_int(size, 16))))), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28072.69-28072.70");
    var accdesc : AccessDescriptor = accdesc_in;
    if HaveLSE2Ext() then {
        assert(AllInAlignedQuantity(address, size, 16), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28075.54-28075.55")
    } else {
        assert(IsAligned__1(address, size), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28077.42-28077.43")
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveMTE2Ext(), accdesc.tagchecked) then {
        accdesc.tagchecked = AArch64_AccessIsTagChecked(address, accdesc)
    };
    var memaddrdesc : AddressDescriptor = AArch64_TranslateAddress(address, accdesc, aligned, size);
    if IsFault(memaddrdesc) then {
        AArch64_Abort(address, memaddrdesc.fault)
    };
    if $[overloaded { "name" = "!=", "is_infix" = true }] neq_any(memaddrdesc.memattrs.shareability, Shareability_NSH) then {
        ClearExclusiveByAddress(memaddrdesc.paddress, ProcessorID(), size)
    };
    if HaveTME() then {
        if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(accdesc.transactional, not_bool(MemHasTransactionalAccess(memaddrdesc.memattrs))) then {
            FailTransaction(TMFailure_IMP, false)
        };
        ()
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveMTE2Ext(), accdesc.tagchecked) then {
        let ptag : bits(4) = AArch64_PhysicalTag(address);
        if not_bool(AArch64_CheckTag(memaddrdesc, accdesc, ptag)) then {
            AArch64_TagCheckFault(address, accdesc)
        };
        ()
    };
    if SPESampleInFlight then {
        let is_load : bool = false;
        SPESampleLoadStore(is_load, accdesc, memaddrdesc)
    };
    var memstatus : PhysMemRetStatus = undefined_PhysMemRetStatus();
    var atomic : bool = undefined_bool();
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(memaddrdesc.memattrs.memtype, MemType_Normal), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(memaddrdesc.memattrs.inner.attrs, MemAttr_WB)), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(memaddrdesc.memattrs.outer.attrs, MemAttr_WB)) then {
        atomic = true
    } else if $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool(accdesc.exclusive, accdesc.atomicop), accdesc.acqsc), accdesc.acqpc), accdesc.relsc) then {
        if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(not_bool(aligned), not_bool(ConstrainUnpredictableBool(Unpredictable_MISALIGNEDATOMIC))) then {
            AArch64_Abort(address, AlignmentFault(accdesc))
        } else {
            atomic = true
        }
    } else if aligned then {
        atomic = not_bool(ispair)
    } else {
        atomic = __IMPDEF_boolean("FEAT_LSE2: access is atomic")
    };
    if atomic then {
        let memstatus : PhysMemRetStatus = PhysMemWrite(memaddrdesc, size, accdesc, None(), value_name);
        if IsFault__2(memstatus) then {
            HandleExternalWriteAbort(memstatus, memaddrdesc, size, accdesc)
        };
        ()
    } else if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(aligned, ispair) then {
        assert($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(size, 8), $[overloaded { "name" = "==", "is_infix" = true }] eq_int(size, 16)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28128.37-28128.38");
        let 'halfsize = $[overloaded { "name" = "DIV", "is_infix" = false }] ediv_nat(size, 2);
        var highhalf : bits('halfsize * 8) = undefined_bitvector(mult_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 8));
        var lowhalf : bits('halfsize * 8) = undefined_bitvector(mult_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 8));
        (highhalf @ lowhalf) = value_name;
        memstatus : PhysMemRetStatus = PhysMemWrite(memaddrdesc, halfsize, accdesc, None(), lowhalf);
        if IsFault__2(memstatus) then {
            HandleExternalWriteAbort(memstatus, memaddrdesc, halfsize, accdesc)
        };
        memaddrdesc.paddress.address = $[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(memaddrdesc.paddress.address, halfsize);
        let memstatus : PhysMemRetStatus = PhysMemWrite(memaddrdesc, halfsize, accdesc, None(), highhalf);
        if IsFault__2(memstatus) then {
            HandleExternalWriteAbort(memstatus, memaddrdesc, halfsize, accdesc)
        };
        ()
    } else {
        foreach (i
        from 0
        to $[overloaded { "name" = "-", "is_infix" = true }] sub_atom(size, 1)
        by 1
        in inc) {
            memstatus = PhysMemWrite(memaddrdesc, 1, accdesc, None(), $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(value_name, $[overloaded { "name" = "+", "is_infix" = true }] add_atom($[overloaded { "name" = "*", "is_infix" = true }] mult_atom(8, i), 7), $[overloaded { "name" = "*", "is_infix" = true }] mult_atom(8, i)));
            if IsFault__2(memstatus) then {
                HandleExternalWriteAbort(memstatus, memaddrdesc, 1, accdesc)
            };
            memaddrdesc.paddress.address = $[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(memaddrdesc.paddress.address, 1)
        }
    };
    return()
}

val AArch64_MemSingle_set : forall ('aligned : Bool) ('size : Int), 'size in {1, 2, 4, 8, 16}.
  (bitvector(64), int('size), AccessDescriptor, bool('aligned), bitvector('size * 8)) -> unit

$[complete]
function AArch64_MemSingle_set (address, size, accdesc, aligned, value_name) = {
    let ispair : bool = false;
    $[setter] AArch64_MemSingle_set__1(address, size, accdesc, aligned, ispair, value_name);
    return()
}

val Mem_read__2 : forall ('highestAddressfirst : Bool) ('ispair : Bool) ('size : Int), 'size in {1, 2, 4, 8, 16}.
  (bitvector(64), int('size), AccessDescriptor, bool('ispair), bool('highestAddressfirst)) -> bitvector('size * 8)

$[complete]
function Mem_read__2 (address, size, accdesc, ispair, highestAddressfirst) = {
    var c : Constraint = undefined_Constraint();
    let 'halfsize = $[overloaded { "name" = "DIV", "is_infix" = false }] ediv_nat(size, 2);
    var value_name : bits('size * 8) = undefined_bitvector(mult_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 8));
    let 'alignment = if ispair then halfsize else size;
    var aligned : bool = IsAligned__1(address, alignment);
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(not_bool(aligned), AArch64_UnalignedAccessFaults(accdesc, address, size)) then {
        AArch64_Abort(address, AlignmentFault(accdesc))
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(accdesc.acctype, AccessType_ASIMD), $[overloaded { "name" = "==", "is_infix" = true }] eq_int(size, 16)), IsAligned__1(address, 8)) then {
        let lowhalf : bits('halfsize * 8) = AArch64_MemSingle_read__1(address, halfsize, accdesc, aligned, ispair);
        let highhalf : bits('halfsize * 8) = AArch64_MemSingle_read__1($[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(address, halfsize), halfsize, accdesc, aligned, ispair);
        value_name = $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(highhalf, lowhalf)
    } else if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveLSE2Ext(), AllInAlignedQuantity(address, size, 16)) then {
        value_name = AArch64_MemSingle_read__1(address, size, accdesc, aligned, ispair)
    } else if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(ispair, aligned) then {
        assert(or_bool(or_bool(or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 1), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 2)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 4)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 8)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28194.52-28194.53");
        var highhalf : bits('halfsize * 8) = undefined_bitvector(mult_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 8));
        var lowhalf : bits('halfsize * 8) = undefined_bitvector(mult_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 8));
        if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveLRCPC3Ext(), highestAddressfirst) then {
            highhalf = AArch64_MemSingle_read($[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(address, halfsize), halfsize, accdesc, aligned);
            lowhalf = AArch64_MemSingle_read(address, halfsize, accdesc, aligned)
        } else {
            lowhalf = AArch64_MemSingle_read(address, halfsize, accdesc, aligned);
            highhalf = AArch64_MemSingle_read($[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(address, halfsize), halfsize, accdesc, aligned)
        };
        value_name = $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(highhalf, lowhalf)
    } else if aligned then {
        value_name = AArch64_MemSingle_read__1(address, size, accdesc, aligned, ispair)
    } else {
        assert($[overloaded { "name" = ">", "is_infix" = true }] gt_int(size, 1), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28208.23-28208.24");
        assert(or_bool(or_bool(or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 1), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 2)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 4)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 8)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28209.52-28209.53");
        var highhalf : bits('halfsize * 8) = undefined_bitvector(mult_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 8));
        var lowhalf : bits('halfsize * 8) = undefined_bitvector(mult_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 8));
        if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveLRCPC3Ext(), ispair), highestAddressfirst) then {
            foreach (i
            from 0
            to $[overloaded { "name" = "-", "is_infix" = true }] sub_atom(halfsize, 1)
            by 1
            in inc) {
                highhalf[$[overloaded { "name" = "+", "is_infix" = true }] add_atom($[overloaded { "name" = "*", "is_infix" = true }] mult_atom(8, i), 7) .. $[overloaded { "name" = "*", "is_infix" = true }] mult_atom(8, i)] = AArch64_MemSingle_read($[overloaded { "name" = "+", "is_infix" = true }] add_bits_int($[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(address, halfsize), i), 1, accdesc, aligned)
            };
            foreach (i
            from 0
            to $[overloaded { "name" = "-", "is_infix" = true }] sub_atom(halfsize, 1)
            by 1
            in inc) {
                lowhalf[$[overloaded { "name" = "+", "is_infix" = true }] add_atom($[overloaded { "name" = "*", "is_infix" = true }] mult_atom(8, i), 7) .. $[overloaded { "name" = "*", "is_infix" = true }] mult_atom(8, i)] = AArch64_MemSingle_read($[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(address, i), 1, accdesc, aligned)
            };
            value_name = $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(highhalf, lowhalf)
        } else {
            value_name[7 .. 0] = AArch64_MemSingle_read(address, 1, accdesc, aligned);
            let c : Constraint = ConstrainUnpredictable(Unpredictable_DEVPAGE2);
            assert($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_FAULT), $[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_NONE)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28223.63-28223.64");
            if $[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_NONE) then {
                aligned = true
            };
            foreach (i
            from 1
            to $[overloaded { "name" = "-", "is_infix" = true }] sub_atom(size, 1)
            by 1
            in inc) {
                value_name[$[overloaded { "name" = "+", "is_infix" = true }] add_atom($[overloaded { "name" = "*", "is_infix" = true }] mult_atom(8, i), 7) .. $[overloaded { "name" = "*", "is_infix" = true }] mult_atom(8, i)] = AArch64_MemSingle_read($[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(address, i), 1, accdesc, aligned)
            }
        }
    };
    if BigEndian(accdesc.acctype) then {
        value_name = $[overloaded { "name" = "BigEndianReverse", "is_infix" = false }] reverse_endianness(value_name)
    };
    let value_name = value_name;
    return(value_name)
}

val Mem_read : forall ('size : Int), ('size * 8) >= 0.
  (bitvector(64), int('size), AccessDescriptor) -> bitvector('size * 8)

$[complete]
function Mem_read (address, size, accdesc) = {
    let ispair : bool = false;
    let highestAddressfirst : bool = false;
    assert(or_bool(or_bool(or_bool(or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 1), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 2)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 4)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 8)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 16)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28168.48-28168.49");
    return(Mem_read__2(address, size, accdesc, ispair, highestAddressfirst))
}

val Mem_read__1 : forall ('ispair : Bool) ('size : Int), ('size * 8) >= 0.
  (bitvector(64), int('size), AccessDescriptor, bool('ispair)) -> bitvector('size * 8)

$[complete]
function Mem_read__1 (address, size, accdesc, ispair) = {
    let highestAddressfirst : bool = false;
    assert(or_bool(or_bool(or_bool(or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 1), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 2)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 4)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 8)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 16)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28174.48-28174.49");
    return(Mem_read__2(address, size, accdesc, ispair, highestAddressfirst))
}

val Mem_set__2 : forall ('highestAddressfirst : Bool) ('ispair : Bool) ('size : Int), ('size * 8) >= 0.
  (bitvector(64), int('size), AccessDescriptor, bool('ispair), bool('highestAddressfirst), bitvector('size * 8)) -> unit

$[complete]
function Mem_set__2 (address, size, accdesc, ispair, highestAddressfirst, value_in_name) = {
    var c : Constraint = undefined_Constraint();
    var joinedpair : bool = undefined_bool();
    let 'halfsize = $[overloaded { "name" = "DIV", "is_infix" = false }] ediv_nat(size, 2);
    var value_name : bits('size * 8) = value_in_name;
    let 'alignment = if ispair then halfsize else size;
    var aligned : bool = IsAligned__1(address, alignment);
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(not_bool(aligned), AArch64_UnalignedAccessFaults(accdesc, address, size)) then {
        AArch64_Abort(address, AlignmentFault(accdesc))
    };
    if BigEndian(accdesc.acctype) then {
        assert(or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(mult_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 8), 8), or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(mult_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 8), 16), or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(mult_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 8), 32), or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(mult_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 8), 64), $[overloaded { "name" = "==", "is_infix" = true }] eq_int(mult_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 8), 128))))), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28271.116-28271.117");
        value_name = $[overloaded { "name" = "BigEndianReverse", "is_infix" = false }] reverse_endianness(value_name)
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(accdesc.acctype, AccessType_ASIMD), $[overloaded { "name" = "==", "is_infix" = true }] eq_int(size, 16)), IsAligned__1(address, 8)) then {
        assert($[overloaded { "name" = ">", "is_infix" = true }] gt_int(halfsize, 0), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28275.27-28275.28");
        var highhalf : bits('halfsize * 8) = undefined_bitvector(mult_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 8));
        var lowhalf : bits('halfsize * 8) = undefined_bitvector(mult_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 8));
        (highhalf @ lowhalf) = value_name;
        $[setter] AArch64_MemSingle_set__1(address, halfsize, accdesc, aligned, ispair, lowhalf);
        $[setter] AArch64_MemSingle_set__1($[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(address, halfsize), halfsize, accdesc, aligned, ispair, highhalf)
    } else if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveLSE2Ext(), AllInAlignedQuantity(address, size, 16)) then {
        assert(or_bool(or_bool(or_bool(or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 1), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 2)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 4)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 8)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 16)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28282.52-28282.53");
        $[setter] AArch64_MemSingle_set__1(address, size, accdesc, aligned, ispair, value_name)
    } else if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(ispair, aligned) then {
        let joinedpair : bool = false;
        assert($[overloaded { "name" = ">", "is_infix" = true }] gt_int(halfsize, 0), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28286.27-28286.28");
        var highhalf : bits('halfsize * 8) = undefined_bitvector(mult_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 8));
        var lowhalf : bits('halfsize * 8) = undefined_bitvector(mult_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 8));
        assert($[overloaded { "name" = "==", "is_infix" = true }] eq_int(mult_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 8), add_atom(mult_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 8), mult_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 8))), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28289.69-28289.70");
        (highhalf @ lowhalf) = value_name;
        if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveLRCPC3Ext(), highestAddressfirst) then {
            assert(or_bool(or_bool(or_bool(or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 1), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 2)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 4)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 8)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 16)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28292.60-28292.61");
            $[setter] AArch64_MemSingle_set__1($[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(address, halfsize), halfsize, accdesc, aligned, joinedpair, highhalf);
            $[setter] AArch64_MemSingle_set__1(address, halfsize, accdesc, aligned, joinedpair, lowhalf)
        } else {
            assert(or_bool(or_bool(or_bool(or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 1), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 2)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 4)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 8)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 16)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28296.60-28296.61");
            $[setter] AArch64_MemSingle_set__1(address, halfsize, accdesc, aligned, joinedpair, lowhalf);
            $[setter] AArch64_MemSingle_set__1($[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(address, halfsize), halfsize, accdesc, aligned, joinedpair, highhalf)
        }
    } else if aligned then {
        assert(or_bool(or_bool(or_bool(or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 1), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 2)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 4)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 8)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 16)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28301.52-28301.53");
        $[setter] AArch64_MemSingle_set__1(address, size, accdesc, aligned, ispair, value_name)
    } else {
        assert($[overloaded { "name" = ">", "is_infix" = true }] gt_int(size, 1), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28304.23-28304.24");
        var highhalf : bits('halfsize * 8) = undefined_bitvector(mult_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 8));
        var lowhalf : bits('halfsize * 8) = undefined_bitvector(mult_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 8));
        if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveLRCPC3Ext(), ispair), highestAddressfirst) then {
            assert($[overloaded { "name" = "==", "is_infix" = true }] eq_int(mult_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(size), 8), add_atom(mult_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 8), mult_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(halfsize), 8))), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28308.73-28308.74");
            (highhalf @ lowhalf) = value_name;
            foreach (i
            from 0
            to $[overloaded { "name" = "-", "is_infix" = true }] sub_atom(halfsize, 1)
            by 1
            in inc) {
                $[setter] AArch64_MemSingle_set($[overloaded { "name" = "+", "is_infix" = true }] add_bits_int($[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(address, halfsize), i), 1, accdesc, aligned, $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(highhalf, $[overloaded { "name" = "+", "is_infix" = true }] add_atom($[overloaded { "name" = "*", "is_infix" = true }] mult_atom(8, i), 7), $[overloaded { "name" = "*", "is_infix" = true }] mult_atom(8, i)))
            };
            foreach (i
            from 0
            to $[overloaded { "name" = "-", "is_infix" = true }] sub_atom(halfsize, 1)
            by 1
            in inc) {
                $[setter] AArch64_MemSingle_set($[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(address, i), 1, accdesc, aligned, $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(lowhalf, $[overloaded { "name" = "+", "is_infix" = true }] add_atom($[overloaded { "name" = "*", "is_infix" = true }] mult_atom(8, i), 7), $[overloaded { "name" = "*", "is_infix" = true }] mult_atom(8, i)))
            }
        } else {
            $[setter] AArch64_MemSingle_set(address, 1, accdesc, aligned, $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(value_name, 7, 0));
            let c : Constraint = ConstrainUnpredictable(Unpredictable_DEVPAGE2);
            assert($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_FAULT), $[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_NONE)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28319.63-28319.64");
            if $[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_NONE) then {
                aligned = true
            };
            foreach (i
            from 1
            to $[overloaded { "name" = "-", "is_infix" = true }] sub_atom(size, 1)
            by 1
            in inc) {
                $[setter] AArch64_MemSingle_set($[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(address, i), 1, accdesc, aligned, $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(value_name, $[overloaded { "name" = "+", "is_infix" = true }] add_atom($[overloaded { "name" = "*", "is_infix" = true }] mult_atom(8, i), 7), $[overloaded { "name" = "*", "is_infix" = true }] mult_atom(8, i)))
            }
        }
    };
    return()
}

val Mem_set : forall ('size : Int), ('size * 8) >= 0.
  (bitvector(64), int('size), AccessDescriptor, bitvector('size * 8)) -> unit

$[complete]
function Mem_set (address, size, accdesc, value_in_name) = {
    let ispair : bool = false;
    let highestAddressfirst : bool = false;
    $[setter] Mem_set__2(address, size, accdesc, ispair, highestAddressfirst, value_in_name)
}

val Mem_set__1 : forall ('ispair : Bool) ('size : Int), ('size * 8) >= 0.
  (bitvector(64), int('size), AccessDescriptor, bool('ispair), bitvector('size * 8)) -> unit

$[complete]
function Mem_set__1 (address, size, accdesc, ispair, value_in_name) = {
    let highestAddressfirst : bool = false;
    $[setter] Mem_set__2(address, size, accdesc, ispair, highestAddressfirst, value_in_name)
}

val AArch64_AdvSIMDFPAccessTrap : bitvector(2) -> unit

$[complete]
$[spliced]
function AArch64_AdvSIMDFPAccessTrap target_el = throw(Error_ImplementationDefined("bridge-cut AArch64_AdvSIMDFPAccessTrap"))

val SMEAccessTrap : (SMEExceptionType, bitvector(2)) -> unit

$[complete]
$[spliced]
function SMEAccessTrap (etype, target_el_in) = throw(Error_ImplementationDefined("bridge-cut SMEAccessTrap"))

val GCSPCREnabled : bitvector(2) -> bool

$[complete]
function GCSPCREnabled el = {
    return($[overloaded { "name" = "&", "is_infix" = true }] and_bool(GCSPCRSelected(el), GCSEnabled(el)))
}

val GCSReturnValueCheckEnabled : bitvector(2) -> bool

$[complete]
function GCSReturnValueCheckEnabled el = {
    if UsingAArch32() then {
        return(false)
    };
    $[complete] match el {
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL0) => {
          return($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_GCSCRE0_EL1_Type_RVCHKEN(GCSCRE0_EL1), 0b1))
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL1) => {
          return($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_GCSCR_EL1_Type_RVCHKEN(GCSCR_EL1), 0b1))
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL2) => {
          return($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_GCSCR_EL2_Type_RVCHKEN(GCSCR_EL2), 0b1))
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL3) => {
          return($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_GCSCR_EL3_Type_RVCHKEN(GCSCR_EL3), 0b1))
      },
      _ => {
          return(undefined_bool() : bool)
      }
    }
}

val GetCurrentGCSPointer : unit -> bitvector(64)

$[complete]
function GetCurrentGCSPointer () = {
    var ptr : bits(64) = undefined_bitvector(64);
    $[complete] match PSTATE.EL {
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL0) => {
          ptr = $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(_get_GCSPR_EL0_Type_PTR(GCSPR_EL0), 0b000)
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL1) => {
          ptr = $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(_get_GCSPR_EL1_Type_PTR(GCSPR_EL1), 0b000)
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL2) => {
          ptr = $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(_get_GCSPR_EL2_Type_PTR(GCSPR_EL2), 0b000)
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL3) => {
          ptr = $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(_get_GCSPR_EL3_Type_PTR(GCSPR_EL3), 0b000)
      },
      _ => ()
    };
    return(ptr)
}

val SetCurrentGCSPointer : bitvector(64) -> unit

$[complete]
function SetCurrentGCSPointer ptr = {
    $[complete] match PSTATE.EL {
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL0) => {
          GCSPR_EL0.bits[63 .. 3] = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(ptr, 63, 3)
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL1) => {
          GCSPR_EL1.bits[63 .. 3] = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(ptr, 63, 3)
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL2) => {
          GCSPR_EL2.bits[63 .. 3] = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(ptr, 63, 3)
      },
      ? if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(?, EL3) => {
          GCSPR_EL3.bits[63 .. 3] = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(ptr, 63, 3)
      },
      _ => ()
    };
    return()
}

val AddGCSRecord : bitvector(64) -> unit

$[complete]
function AddGCSRecord vaddress = {
    let accdesc : AccessDescriptor = CreateAccDescGCS(PSTATE.EL, MemOp_STORE);
    var ptr : bits(64) = GetCurrentGCSPointer();
    $[setter] Mem_set($[overloaded { "name" = "-", "is_infix" = true }] sub_bits_int(ptr, 8), 8, accdesc, vaddress);
    let ptr : bits(64) = $[overloaded { "name" = "-", "is_infix" = true }] sub_bits_int(ptr, 8);
    SetCurrentGCSPointer(ptr);
    return()
}

val GCSDataCheckException : GCSInstruction -> unit

$[complete]
$[spliced]
function GCSDataCheckException gcsinst_type = throw(Error_ImplementationDefined("bridge-cut GCSDataCheckException"))

val LoadCheckGCSRecord : (bitvector(64), GCSInstruction) -> bitvector(64)

$[complete]
function LoadCheckGCSRecord (vaddress, gcsinst_type) = {
    let accdesc : AccessDescriptor = CreateAccDescGCS(PSTATE.EL, MemOp_LOAD);
    let ptr : bits(64) = GetCurrentGCSPointer();
    let recorded_va : bits(64) = Mem_read(ptr, 8, accdesc);
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(GCSReturnValueCheckEnabled(PSTATE.EL), $[overloaded { "name" = "!=", "is_infix" = true }] neq_bits(recorded_va, vaddress)) then {
        GCSDataCheckException(gcsinst_type)
    };
    return(recorded_va)
}

val AArch64_CheckFPAdvSIMDTrap : unit -> unit

$[complete]
function AArch64_CheckFPAdvSIMDTrap () = {
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveEL(EL3), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_CPTR_EL3_Type_TFP(CPTR_EL3), 0b1)), EL3SDDUndefPriority()) then {
        throw(Error_Undefined())
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL0), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL1), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL2))), EL2Enabled()) then {
        if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveVirtHostExt(), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_HCR_EL2_Type_E2H(HCR_EL2), 0b1)) then {
            var disabled : bool = undefined_bool();
            $[complete] match _get_CPTR_EL2_Type_FPEN(CPTR_EL2) {
              [_, 0b0] => {
                  disabled = true
              },
              0b01 => {
                  disabled = $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL0), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_HCR_EL2_Type_TGE(HCR_EL2), 0b1))
              },
              _ : bitvector(2) => {
                  disabled = false
              }
            };
            let disabled = disabled;
            if disabled then {
                AArch64_AdvSIMDFPAccessTrap(EL2)
            };
            ()
        } else {
            if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_CPTR_EL2_Type_TFP(CPTR_EL2), 0b1) then {
                AArch64_AdvSIMDFPAccessTrap(EL2)
            };
            ()
        }
    };
    if HaveEL(EL3) then {
        if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(_get_CPTR_EL3_Type_TFP(CPTR_EL3), 0b1) then {
            if EL3SDDUndef() then {
                throw(Error_Undefined())
            } else {
                AArch64_AdvSIMDFPAccessTrap(EL3)
            }
        };
        ()
    };
    ()
}

val AArch64_CheckFPEnabled : unit -> unit

$[complete]
function AArch64_CheckFPEnabled () = {
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL0), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL1)), not_bool(IsInHost())) then {
        var disabled : bool = undefined_bool();
        $[complete] match _get_CPACR_EL1_Type_FPEN(CPACR_EL1) {
          [_, 0b0] => {
              disabled = true
          },
          0b01 => {
              disabled = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.EL, EL0)
          },
          _ : bitvector(2) => {
              disabled = false
          }
        };
        let disabled = disabled;
        if disabled then {
            AArch64_AdvSIMDFPAccessTrap(EL1)
        };
        ()
    };
    AArch64_CheckFPAdvSIMDTrap()
}

val AArch64_CheckFPAdvSIMDEnabled : unit -> unit

$[complete]
function AArch64_CheckFPAdvSIMDEnabled () = {
    AArch64_CheckFPEnabled();
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveSME(), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(PSTATE.SM, 0b1)), not_bool(IsFullA64Enabled())) then {
        SMEAccessTrap(SMEExceptionType_Streaming, PSTATE.EL)
    };
    ()
}

val CheckFPEnabled64 : unit -> unit

$[complete]
function CheckFPEnabled64 () = {
    AArch64_CheckFPEnabled()
}

val CheckFPAdvSIMDEnabled64 : unit -> unit

$[complete]
function CheckFPAdvSIMDEnabled64 () = {
    AArch64_CheckFPAdvSIMDEnabled()
}

val SPESampleGeneralPurposeLoadStore : unit -> unit

$[complete]
function SPESampleGeneralPurposeLoadStore () = {
    SPESampleClass = 0b01;
    SPESampleSubclass[7 .. 1] = Zeros(7);
    SPESampleSubclassValid = true
}

val SPESampleSIMDFPLoadStore : unit -> unit

$[complete]
function SPESampleSIMDFPLoadStore () = {
    SPESampleClass = 0b01;
    SPESampleSubclass[7 .. 1] = 0b0000010;
    SPESampleSubclassValid = true
}

val BranchNotTaken : forall ('branch_conditional : Bool).
  (BranchType, bool('branch_conditional)) -> unit

$[complete]
function BranchNotTaken (branchtype, branch_conditional) = {
    let branchtaken : bool = false;
    if HaveStatisticalProfiling() then {
        SPEBranch(__UNKNOWN_bits(64), branchtype, branch_conditional, branchtaken)
    };
    return()
}

val DecodeRegExtend : bitvector(3) -> ExtendType

$[complete]
function DecodeRegExtend op = {
    $[complete] match op {
      0b000 => {
          return(ExtendType_UXTB)
      },
      0b001 => {
          return(ExtendType_UXTH)
      },
      0b010 => {
          return(ExtendType_UXTW)
      },
      0b011 => {
          return(ExtendType_UXTX)
      },
      0b100 => {
          return(ExtendType_SXTB)
      },
      0b101 => {
          return(ExtendType_SXTH)
      },
      0b110 => {
          return(ExtendType_SXTW)
      },
      0b111 => {
          return(ExtendType_SXTX)
      },
      _ => {
          return(undefined_ExtendType() : ExtendType)
      }
    }
}

val ExtendReg : forall ('N : Int) ('reg : Int) ('shift : Int), ('N >= 0 & ('N == 8 | 'N == 16 | 'N == 32 | 'N == 64 | not(('shift >= 0 & 'shift <= 4)))).
  (int('reg), ExtendType, int('shift), int('N)) -> bitvector('N)

$[complete]
function ExtendReg (reg, exttype, shift, N) = {
    assert($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = ">=", "is_infix" = true }] gteq_int(shift, 0), $[overloaded { "name" = "<=", "is_infix" = true }] lteq_int(shift, 4)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:35782.34-35782.35");
    let val_name : bits('N) = X_read(reg, N);
    var is_unsigned : bool = undefined_bool();
    var len : int = undefined_int();
    $[complete] match exttype {
      ExtendType_SXTB => {
          is_unsigned = false;
          len = 8
      },
      ExtendType_SXTH => {
          is_unsigned = false;
          len = 16
      },
      ExtendType_SXTW => {
          is_unsigned = false;
          len = 32
      },
      ExtendType_SXTX => {
          is_unsigned = false;
          len = 64
      },
      ExtendType_UXTB => {
          is_unsigned = true;
          len = 8
      },
      ExtendType_UXTH => {
          is_unsigned = true;
          len = 16
      },
      ExtendType_UXTW => {
          is_unsigned = true;
          len = 32
      },
      ExtendType_UXTX => {
          is_unsigned = true;
          len = 64
      }
    };
    let is_unsigned = is_unsigned;
    let 'len = $[overloaded { "name" = "Min", "is_infix" = false }] min_int(len, $[overloaded { "name" = "-", "is_infix" = true }] sub_atom(N, shift));
    assert(or_bool(lteq_int(0, sub_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(len), 1)), not_bool(and_bool(gteq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(shift), 0), lteq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(shift), 4)))), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:35822.73-35822.74");
    return(Extend($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(val_name, $[overloaded { "name" = "-", "is_infix" = true }] sub_atom(len, 1), 0), Zeros(shift)), N, is_unsigned))
}

val DecodeShift : bitvector(2) -> ShiftType

$[complete]
function DecodeShift op = {
    $[complete] match op {
      0b00 => {
          return(ShiftType_LSL)
      },
      0b01 => {
          return(ShiftType_LSR)
      },
      0b10 => {
          return(ShiftType_ASR)
      },
      0b11 => {
          return(ShiftType_ROR)
      },
      _ => {
          return(undefined_ShiftType() : ShiftType)
      }
    }
}

val ShiftReg : forall ('N : Int) ('amount : Int) ('reg : Int), 'N in {8, 16, 32, 64}.
  (int('reg), ShiftType, int('amount), int('N)) -> bitvector('N)

$[complete]
function ShiftReg (reg, shiftype, amount, N) = {
    var result : bits('N) = X_read(reg, N);
    $[complete] match shiftype {
      ShiftType_LSL => {
          result = $[overloaded { "name" = "LSL", "is_infix" = false }] sail_shiftleft(result, amount)
      },
      ShiftType_LSR => {
          result = $[overloaded { "name" = "LSR", "is_infix" = false }] sail_shiftright(result, amount)
      },
      ShiftType_ASR => {
          result = $[overloaded { "name" = "ASR", "is_infix" = false }] sail_arith_shiftright(result, amount)
      },
      ShiftType_ROR => {
          assert(and_bool(gt_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(N), 0), gteq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(amount), 0)), "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:35865.52-35865.53");
          result = ROR(result, amount)
      }
    };
    return(result)
}

val Prefetch : (bitvector(64), bitvector(5)) -> unit

$[complete]
$[spliced]
function Prefetch (address, prfop) = throw(Error_ImplementationDefined("bridge-cut Prefetch"))

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface.sail

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/read_write.sail

$sail_internal 

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/read_write.sail

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/barrier.sail

$sail_internal 

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/barrier.sail

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface.sail

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/tlbi.sail

$sail_internal 

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/common.sail

$sail_internal 

$target_set emulator_or_isla isla c cpp ocaml interpreter systemverilog

$target_set emulator c cpp ocaml interpreter systemverilog

$target_set prover lem coq lean

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/common.sail

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/tlbi.sail

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/exception.sail

$sail_internal 

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/common.sail

$sail_internal 

$target_set emulator_or_isla isla c cpp ocaml interpreter systemverilog

$target_set emulator c cpp ocaml interpreter systemverilog

$target_set prover lem coq lean

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/common.sail

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/exception.sail

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/cache_op.sail

$sail_internal 

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/common.sail

$sail_internal 

$target_set emulator_or_isla isla c cpp ocaml interpreter systemverilog

$target_set emulator c cpp ocaml interpreter systemverilog

$target_set prover lem coq lean

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/common.sail

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/cache_op.sail

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/translation.sail

$sail_internal 

$include_start /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/common.sail

$sail_internal 

$target_set emulator_or_isla isla c cpp ocaml interpreter systemverilog

$target_set emulator c cpp ocaml interpreter systemverilog

$target_set prover lem coq lean

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/common.sail

$include_end /home/ubuntu/.opam/sail/bin/../share/sail/lib/concurrency_interface/translation.sail

val AArch64_SetLSInstructionSyndrome : forall ('Rt : Int) ('acq_rel : Bool) ('sign_extend : Bool) ('sixty_four : Bool) ('size : Int).
  (int('size), bool('sign_extend), int('Rt), bool('sixty_four), bool('acq_rel)) -> unit

$[complete]
function AArch64_SetLSInstructionSyndrome (size, sign_extend, Rt, sixty_four, acq_rel) = ()

val execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg : forall ('d : Int) ('datasize : Int) ('m : Int) ('n : Int) ('setflags : Bool) ('shift_amount : Int) ('sub_op : Bool), (0 <= 'shift_amount & 'shift_amount <= 63 & 0 <= 'n & 'n <= 31 & 0 <= 'm & 'm <= 31 & 'datasize in {32, 64} & 0 <= 'd & 'd <= 31).
  (int('d), int('datasize), int('m), int('n), bool('setflags), int('shift_amount), ShiftType, bool('sub_op)) -> unit

$[complete]
function execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg (d, datasize, m, n, setflags, shift_amount, shift_type, sub_op) = {
    var result : bits('datasize) = undefined_bitvector($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize));
    let operand1 : bits('datasize) = X_read(n, datasize);
    var operand2 : bits('datasize) = ShiftReg(m, shift_type, shift_amount, datasize);
    var nzcv : bits(4) = undefined_bitvector(4);
    var carry_in : bits(1) = undefined_bitvector(1);
    if sub_op then {
        operand2 = not_vec(operand2);
        carry_in = 0b1
    } else {
        carry_in = 0b0
    };
    (result, nzcv) = AddWithCarry(operand1, operand2, carry_in);
    if setflags then {
        (PSTATE.N @ PSTATE.Z @ PSTATE.C @ PSTATE.V) = nzcv
    };
    $[setter] X_set(d, datasize, result)
}

val decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg : (bitvector(5), bitvector(5), bitvector(6), bitvector(5), bitvector(2), bitvector(1), bitvector(1), bitvector(1)) -> unit

$[complete]
function decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg (Rd, Rn, imm6, Rm, shift, S, op, sf) = {
    let 'd = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rd);
    let 'n = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rn);
    let 'm = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rm);
    let 'datasize = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(sf, 0b1) then
      64
    else
      32;
    let sub_op : bool = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(op, 0b1);
    let setflags : bool = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(S, 0b1);
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(shift, 0b11) then {
        throw(Error_Undefined())
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(sf, 0b0), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(imm6, 5)], 0b1)) then {
        throw(Error_Undefined())
    };
    let shift_type : ShiftType = DecodeShift(shift);
    let 'shift_amount = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(imm6);
    execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg(d, datasize, m, n, setflags, shift_amount, shift_type, sub_op)
}

val decode_adds_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg : (bitvector(5), bitvector(5), bitvector(6), bitvector(5), bitvector(2), bitvector(1), bitvector(1), bitvector(1)) -> unit

$[complete]
function decode_adds_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg (Rd, Rn, imm6, Rm, shift, S, op, sf) = {
    let 'd = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rd);
    let 'n = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rn);
    let 'm = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rm);
    let 'datasize = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(sf, 0b1) then
      64
    else
      32;
    let sub_op : bool = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(op, 0b1);
    let setflags : bool = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(S, 0b1);
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(shift, 0b11) then {
        throw(Error_Undefined())
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(sf, 0b0), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(imm6, 5)], 0b1)) then {
        throw(Error_Undefined())
    };
    let shift_type : ShiftType = DecodeShift(shift);
    let 'shift_amount = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(imm6);
    execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg(d, datasize, m, n, setflags, shift_amount, shift_type, sub_op)
}

val decode_sub_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg : (bitvector(5), bitvector(5), bitvector(6), bitvector(5), bitvector(2), bitvector(1), bitvector(1), bitvector(1)) -> unit

$[complete]
function decode_sub_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg (Rd, Rn, imm6, Rm, shift, S, op, sf) = {
    let 'd = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rd);
    let 'n = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rn);
    let 'm = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rm);
    let 'datasize = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(sf, 0b1) then
      64
    else
      32;
    let sub_op : bool = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(op, 0b1);
    let setflags : bool = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(S, 0b1);
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(shift, 0b11) then {
        throw(Error_Undefined())
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(sf, 0b0), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(imm6, 5)], 0b1)) then {
        throw(Error_Undefined())
    };
    let shift_type : ShiftType = DecodeShift(shift);
    let 'shift_amount = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(imm6);
    execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg(d, datasize, m, n, setflags, shift_amount, shift_type, sub_op)
}

val decode_subs_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg : (bitvector(5), bitvector(5), bitvector(6), bitvector(5), bitvector(2), bitvector(1), bitvector(1), bitvector(1)) -> unit

$[complete]
function decode_subs_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg (Rd, Rn, imm6, Rm, shift, S, op, sf) = {
    let 'd = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rd);
    let 'n = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rn);
    let 'm = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rm);
    let 'datasize = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(sf, 0b1) then
      64
    else
      32;
    let sub_op : bool = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(op, 0b1);
    let setflags : bool = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(S, 0b1);
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(shift, 0b11) then {
        throw(Error_Undefined())
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(sf, 0b0), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(imm6, 5)], 0b1)) then {
        throw(Error_Undefined())
    };
    let shift_type : ShiftType = DecodeShift(shift);
    let 'shift_amount = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(imm6);
    execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg(d, datasize, m, n, setflags, shift_amount, shift_type, sub_op)
}

val execute_aarch64_instrs_integer_arithmetic_add_sub_immediate : forall ('d : Int) ('datasize : Int) ('n : Int) ('setflags : Bool) ('sub_op : Bool), (0 <= 'n & 'n <= 31 & 'datasize in {32, 64} & 0 <= 'd & 'd <= 31).
  (int('d), int('datasize), bitvector('datasize), int('n), bool('setflags), bool('sub_op)) -> unit

$[complete]
function execute_aarch64_instrs_integer_arithmetic_add_sub_immediate (d, datasize, imm, n, setflags, sub_op) = {
    var result : bits('datasize) = undefined_bitvector($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize));
    let operand1 : bits('datasize) = if $[overloaded { "name" = "==", "is_infix" = true }] eq_int(n, 31) then
      $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(SP_read(), $[overloaded { "name" = "-", "is_infix" = true }] sub_atom(datasize, 1), 0)
    else
      X_read(n, datasize);
    var operand2 : bits('datasize) = imm;
    var nzcv : bits(4) = undefined_bitvector(4);
    var carry_in : bits(1) = undefined_bitvector(1);
    if sub_op then {
        operand2 = not_vec(operand2);
        carry_in = 0b1
    } else {
        carry_in = 0b0
    };
    (result, nzcv) = AddWithCarry(operand1, operand2, carry_in);
    if setflags then {
        (PSTATE.N @ PSTATE.Z @ PSTATE.C @ PSTATE.V) = nzcv
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(d, 31), not_bool(setflags)) then {
        $[setter] SP_set($[overloaded { "name" = "ZeroExtend", "is_infix" = false }] ZeroExtend0(result, 64))
    } else {
        $[setter] X_set(d, datasize, result)
    }
}

val decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate : (bitvector(5), bitvector(5), bitvector(12), bitvector(1), bitvector(1), bitvector(1), bitvector(1)) -> unit

$[complete]
function decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate (Rd, Rn, imm12, sh, S, op, sf) = {
    let 'd = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rd);
    let 'n = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rn);
    let 'datasize = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(sf, 0b1) then
      64
    else
      32;
    let sub_op : bool = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(op, 0b1);
    let setflags : bool = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(S, 0b1);
    var imm : bits('datasize) = undefined_bitvector($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize));
    $[complete] match sh {
      0b0 => {
          imm = $[overloaded { "name" = "ZeroExtend", "is_infix" = false }] ZeroExtend0(imm12, datasize)
      },
      _ : bitvector(1) => {
          imm = $[overloaded { "name" = "ZeroExtend", "is_infix" = false }] ZeroExtend0($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(imm12, Zeros(12)), datasize)
      }
    };
    let imm = imm;
    execute_aarch64_instrs_integer_arithmetic_add_sub_immediate(d, datasize, imm, n, setflags, sub_op)
}

val decode_adds_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate : (bitvector(5), bitvector(5), bitvector(12), bitvector(1), bitvector(1), bitvector(1), bitvector(1)) -> unit

$[complete]
function decode_adds_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate (Rd, Rn, imm12, sh, S, op, sf) = {
    let 'd = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rd);
    let 'n = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rn);
    let 'datasize = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(sf, 0b1) then
      64
    else
      32;
    let sub_op : bool = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(op, 0b1);
    let setflags : bool = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(S, 0b1);
    var imm : bits('datasize) = undefined_bitvector($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize));
    $[complete] match sh {
      0b0 => {
          imm = $[overloaded { "name" = "ZeroExtend", "is_infix" = false }] ZeroExtend0(imm12, datasize)
      },
      _ : bitvector(1) => {
          imm = $[overloaded { "name" = "ZeroExtend", "is_infix" = false }] ZeroExtend0($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(imm12, Zeros(12)), datasize)
      }
    };
    let imm = imm;
    execute_aarch64_instrs_integer_arithmetic_add_sub_immediate(d, datasize, imm, n, setflags, sub_op)
}

val decode_sub_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate : (bitvector(5), bitvector(5), bitvector(12), bitvector(1), bitvector(1), bitvector(1), bitvector(1)) -> unit

$[complete]
function decode_sub_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate (Rd, Rn, imm12, sh, S, op, sf) = {
    let 'd = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rd);
    let 'n = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rn);
    let 'datasize = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(sf, 0b1) then
      64
    else
      32;
    let sub_op : bool = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(op, 0b1);
    let setflags : bool = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(S, 0b1);
    var imm : bits('datasize) = undefined_bitvector($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize));
    $[complete] match sh {
      0b0 => {
          imm = $[overloaded { "name" = "ZeroExtend", "is_infix" = false }] ZeroExtend0(imm12, datasize)
      },
      _ : bitvector(1) => {
          imm = $[overloaded { "name" = "ZeroExtend", "is_infix" = false }] ZeroExtend0($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(imm12, Zeros(12)), datasize)
      }
    };
    let imm = imm;
    execute_aarch64_instrs_integer_arithmetic_add_sub_immediate(d, datasize, imm, n, setflags, sub_op)
}

val decode_subs_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate : (bitvector(5), bitvector(5), bitvector(12), bitvector(1), bitvector(1), bitvector(1), bitvector(1)) -> unit

$[complete]
function decode_subs_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate (Rd, Rn, imm12, sh, S, op, sf) = {
    let 'd = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rd);
    let 'n = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rn);
    let 'datasize = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(sf, 0b1) then
      64
    else
      32;
    let sub_op : bool = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(op, 0b1);
    let setflags : bool = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(S, 0b1);
    var imm : bits('datasize) = undefined_bitvector($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize));
    $[complete] match sh {
      0b0 => {
          imm = $[overloaded { "name" = "ZeroExtend", "is_infix" = false }] ZeroExtend0(imm12, datasize)
      },
      _ : bitvector(1) => {
          imm = $[overloaded { "name" = "ZeroExtend", "is_infix" = false }] ZeroExtend0($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(imm12, Zeros(12)), datasize)
      }
    };
    let imm = imm;
    execute_aarch64_instrs_integer_arithmetic_add_sub_immediate(d, datasize, imm, n, setflags, sub_op)
}

val execute_aarch64_instrs_integer_arithmetic_address_pc_rel : forall ('d : Int) ('page : Bool), (0 <= 'd & 'd <= 31).
  (int('d), bitvector(64), bool('page)) -> unit

$[complete]
function execute_aarch64_instrs_integer_arithmetic_address_pc_rel (d, imm, page) = {
    var base : bits(64) = PC_read();
    if page then {
        base[11 .. 0] = Zeros(12)
    };
    $[setter] X_set(d, 64, $[overloaded { "name" = "+", "is_infix" = true }] add_bits(base, imm))
}

val decode_adrp_aarch64_instrs_integer_arithmetic_address_pc_rel : (bitvector(5), bitvector(19), bitvector(2), bitvector(1)) -> unit

$[complete]
function decode_adrp_aarch64_instrs_integer_arithmetic_address_pc_rel (Rd, immhi, immlo, op) = {
    let 'd = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rd);
    let page : bool = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(op, 0b1);
    var imm : bits(64) = undefined_bitvector(64);
    if page then {
        imm = $[overloaded { "name" = "SignExtend", "is_infix" = false }] SignExtend0($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(immhi, immlo), Zeros(12)), 64)
    } else {
        imm = $[overloaded { "name" = "SignExtend", "is_infix" = false }] SignExtend0($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(immhi, immlo), 64)
    };
    execute_aarch64_instrs_integer_arithmetic_address_pc_rel(d, imm, page)
}

val execute_aarch64_instrs_integer_logical_shiftedreg : forall ('d : Int) ('datasize : Int) ('invert : Bool) ('m : Int) ('n : Int) ('setflags : Bool) ('shift_amount : Int), (0 <= 'shift_amount & 'shift_amount <= 63 & 0 <= 'n & 'n <= 31 & 0 <= 'm & 'm <= 31 & 'datasize in {32, 64} & 0 <= 'd & 'd <= 31).
  (int('d), int('datasize), bool('invert), int('m), int('n), LogicalOp, bool('setflags), int('shift_amount), ShiftType) -> unit

$[complete]
function execute_aarch64_instrs_integer_logical_shiftedreg (d, datasize, invert, m, n, op, setflags, shift_amount, shift_type) = {
    let operand1 : bits('datasize) = X_read(n, datasize);
    var operand2 : bits('datasize) = ShiftReg(m, shift_type, shift_amount, datasize);
    var result : bits('datasize) = undefined_bitvector($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize));
    if invert then {
        operand2 = not_vec(operand2)
    };
    $[complete] match op {
      LogicalOp_AND => {
          result = $[overloaded { "name" = "&", "is_infix" = true }] and_vec(operand1, operand2)
      },
      LogicalOp_ORR => {
          result = $[overloaded { "name" = "|", "is_infix" = true }] or_vec(operand1, operand2)
      },
      LogicalOp_EOR => {
          result = $[overloaded { "name" = "EOR", "is_infix" = false }] xor_vec(operand1, operand2)
      }
    };
    let result = result;
    if setflags then {
        (PSTATE.N @ PSTATE.Z @ PSTATE.C @ PSTATE.V) = $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(result, $[overloaded { "name" = "-", "is_infix" = true }] sub_atom(datasize, 1))], IsZeroBit(result)), 0b00)
    };
    $[setter] X_set(d, datasize, result)
}

val decode_and_log_shift_aarch64_instrs_integer_logical_shiftedreg : (bitvector(5), bitvector(5), bitvector(6), bitvector(5), bitvector(1), bitvector(2), bitvector(2), bitvector(1)) -> unit

$[complete]
function decode_and_log_shift_aarch64_instrs_integer_logical_shiftedreg (Rd, Rn, imm6, Rm, N, shift, opc, sf) = {
    let 'd = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rd);
    let 'n = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rn);
    let 'm = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rm);
    let 'datasize = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(sf, 0b1) then
      64
    else
      32;
    var setflags : bool = undefined_bool();
    var op : LogicalOp = undefined_LogicalOp();
    $[complete] match opc {
      0b00 => {
          op = LogicalOp_AND;
          setflags = false
      },
      0b01 => {
          op = LogicalOp_ORR;
          setflags = false
      },
      0b10 => {
          op = LogicalOp_EOR;
          setflags = false
      },
      _ : bitvector(2) => {
          op = LogicalOp_AND;
          setflags = true
      }
    };
    let op = op;
    let setflags = setflags;
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(sf, 0b0), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(imm6, 5)], 0b1)) then {
        throw(Error_Undefined())
    };
    let shift_type : ShiftType = DecodeShift(shift);
    let 'shift_amount = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(imm6);
    let invert : bool = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(N, 0b1);
    execute_aarch64_instrs_integer_logical_shiftedreg(d, datasize, invert, m, n, op, setflags, shift_amount, shift_type)
}

val decode_bic_log_shift_aarch64_instrs_integer_logical_shiftedreg : (bitvector(5), bitvector(5), bitvector(6), bitvector(5), bitvector(1), bitvector(2), bitvector(2), bitvector(1)) -> unit

$[complete]
function decode_bic_log_shift_aarch64_instrs_integer_logical_shiftedreg (Rd, Rn, imm6, Rm, N, shift, opc, sf) = {
    let 'd = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rd);
    let 'n = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rn);
    let 'm = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rm);
    let 'datasize = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(sf, 0b1) then
      64
    else
      32;
    var setflags : bool = undefined_bool();
    var op : LogicalOp = undefined_LogicalOp();
    $[complete] match opc {
      0b00 => {
          op = LogicalOp_AND;
          setflags = false
      },
      0b01 => {
          op = LogicalOp_ORR;
          setflags = false
      },
      0b10 => {
          op = LogicalOp_EOR;
          setflags = false
      },
      _ : bitvector(2) => {
          op = LogicalOp_AND;
          setflags = true
      }
    };
    let op = op;
    let setflags = setflags;
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(sf, 0b0), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(imm6, 5)], 0b1)) then {
        throw(Error_Undefined())
    };
    let shift_type : ShiftType = DecodeShift(shift);
    let 'shift_amount = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(imm6);
    let invert : bool = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(N, 0b1);
    execute_aarch64_instrs_integer_logical_shiftedreg(d, datasize, invert, m, n, op, setflags, shift_amount, shift_type)
}

val decode_eor_log_shift_aarch64_instrs_integer_logical_shiftedreg : (bitvector(5), bitvector(5), bitvector(6), bitvector(5), bitvector(1), bitvector(2), bitvector(2), bitvector(1)) -> unit

$[complete]
function decode_eor_log_shift_aarch64_instrs_integer_logical_shiftedreg (Rd, Rn, imm6, Rm, N, shift, opc, sf) = {
    let 'd = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rd);
    let 'n = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rn);
    let 'm = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rm);
    let 'datasize = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(sf, 0b1) then
      64
    else
      32;
    var setflags : bool = undefined_bool();
    var op : LogicalOp = undefined_LogicalOp();
    $[complete] match opc {
      0b00 => {
          op = LogicalOp_AND;
          setflags = false
      },
      0b01 => {
          op = LogicalOp_ORR;
          setflags = false
      },
      0b10 => {
          op = LogicalOp_EOR;
          setflags = false
      },
      _ : bitvector(2) => {
          op = LogicalOp_AND;
          setflags = true
      }
    };
    let op = op;
    let setflags = setflags;
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(sf, 0b0), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(imm6, 5)], 0b1)) then {
        throw(Error_Undefined())
    };
    let shift_type : ShiftType = DecodeShift(shift);
    let 'shift_amount = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(imm6);
    let invert : bool = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(N, 0b1);
    execute_aarch64_instrs_integer_logical_shiftedreg(d, datasize, invert, m, n, op, setflags, shift_amount, shift_type)
}

val decode_orn_log_shift_aarch64_instrs_integer_logical_shiftedreg : (bitvector(5), bitvector(5), bitvector(6), bitvector(5), bitvector(1), bitvector(2), bitvector(2), bitvector(1)) -> unit

$[complete]
function decode_orn_log_shift_aarch64_instrs_integer_logical_shiftedreg (Rd, Rn, imm6, Rm, N, shift, opc, sf) = {
    let 'd = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rd);
    let 'n = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rn);
    let 'm = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rm);
    let 'datasize = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(sf, 0b1) then
      64
    else
      32;
    var setflags : bool = undefined_bool();
    var op : LogicalOp = undefined_LogicalOp();
    $[complete] match opc {
      0b00 => {
          op = LogicalOp_AND;
          setflags = false
      },
      0b01 => {
          op = LogicalOp_ORR;
          setflags = false
      },
      0b10 => {
          op = LogicalOp_EOR;
          setflags = false
      },
      _ : bitvector(2) => {
          op = LogicalOp_AND;
          setflags = true
      }
    };
    let op = op;
    let setflags = setflags;
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(sf, 0b0), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(imm6, 5)], 0b1)) then {
        throw(Error_Undefined())
    };
    let shift_type : ShiftType = DecodeShift(shift);
    let 'shift_amount = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(imm6);
    let invert : bool = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(N, 0b1);
    execute_aarch64_instrs_integer_logical_shiftedreg(d, datasize, invert, m, n, op, setflags, shift_amount, shift_type)
}

val decode_orr_log_shift_aarch64_instrs_integer_logical_shiftedreg : (bitvector(5), bitvector(5), bitvector(6), bitvector(5), bitvector(1), bitvector(2), bitvector(2), bitvector(1)) -> unit

$[complete]
function decode_orr_log_shift_aarch64_instrs_integer_logical_shiftedreg (Rd, Rn, imm6, Rm, N, shift, opc, sf) = {
    let 'd = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rd);
    let 'n = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rn);
    let 'm = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rm);
    let 'datasize = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(sf, 0b1) then
      64
    else
      32;
    var setflags : bool = undefined_bool();
    var op : LogicalOp = undefined_LogicalOp();
    $[complete] match opc {
      0b00 => {
          op = LogicalOp_AND;
          setflags = false
      },
      0b01 => {
          op = LogicalOp_ORR;
          setflags = false
      },
      0b10 => {
          op = LogicalOp_EOR;
          setflags = false
      },
      _ : bitvector(2) => {
          op = LogicalOp_AND;
          setflags = true
      }
    };
    let op = op;
    let setflags = setflags;
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(sf, 0b0), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(imm6, 5)], 0b1)) then {
        throw(Error_Undefined())
    };
    let shift_type : ShiftType = DecodeShift(shift);
    let 'shift_amount = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(imm6);
    let invert : bool = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(N, 0b1);
    execute_aarch64_instrs_integer_logical_shiftedreg(d, datasize, invert, m, n, op, setflags, shift_amount, shift_type)
}

val execute_aarch64_instrs_branch_unconditional_immediate : (BranchType, bitvector(64)) -> unit

$[complete]
function execute_aarch64_instrs_branch_unconditional_immediate (branch_type, offset) = {
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_any(branch_type, BranchType_DIRCALL) then {
        if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveGCS(), GCSPCREnabled(PSTATE.EL)) then {
            AddGCSRecord($[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(PC_read(), 4))
        };
        $[setter] X_set(30, 64, $[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(PC_read(), 4))
    };
    let branch_conditional : bool = false;
    BranchTo($[overloaded { "name" = "+", "is_infix" = true }] add_bits(PC_read(), offset), branch_type, branch_conditional)
}

val decode_bl_aarch64_instrs_branch_unconditional_immediate : (bitvector(26), bitvector(1)) -> unit

$[complete]
function decode_bl_aarch64_instrs_branch_unconditional_immediate (imm26, op) = {
    let branch_type : BranchType = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(op, 0b1) then
      BranchType_DIRCALL
    else
      BranchType_DIR;
    let offset : bits(64) = $[overloaded { "name" = "SignExtend", "is_infix" = false }] SignExtend0($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(imm26, 0b00), 64);
    execute_aarch64_instrs_branch_unconditional_immediate(branch_type, offset)
}

val execute_aarch64_instrs_branch_conditional_cond : (bitvector(4), bitvector(64)) -> unit

$[complete]
function execute_aarch64_instrs_branch_conditional_cond (condition, offset) = {
    let branch_conditional : bool = true;
    if ConditionHolds(condition) then {
        BranchTo($[overloaded { "name" = "+", "is_infix" = true }] add_bits(PC_read(), offset), BranchType_DIR, branch_conditional)
    } else {
        BranchNotTaken(BranchType_DIR, branch_conditional)
    }
}

val decode_b_cond_aarch64_instrs_branch_conditional_cond : (bitvector(4), bitvector(19)) -> unit

$[complete]
function decode_b_cond_aarch64_instrs_branch_conditional_cond (cond, imm19) = {
    let offset : bits(64) = $[overloaded { "name" = "SignExtend", "is_infix" = false }] SignExtend0($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(imm19, 0b00), 64);
    let condition : bits(4) = cond;
    execute_aarch64_instrs_branch_conditional_cond(condition, offset)
}

val execute_aarch64_instrs_vector_logical : forall ('datasize : Int) ('rd : Int), (0 <= 'rd & 'rd <= 31 & 'datasize in {64, 128}).
  (int('datasize), bitvector('datasize), ImmediateOp, int('rd)) -> unit

$[complete]
function execute_aarch64_instrs_vector_logical (datasize, imm, operation, rd) = {
    CheckFPAdvSIMDEnabled64();
    var operand : bits('datasize) = undefined_bitvector($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize));
    var result : bits('datasize) = undefined_bitvector($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize));
    $[complete] match operation {
      ImmediateOp_MOVI => {
          result = imm
      },
      ImmediateOp_MVNI => {
          result = not_vec(imm)
      },
      ImmediateOp_ORR => {
          let operand : bits('datasize) = V_read(rd, datasize);
          result = $[overloaded { "name" = "|", "is_infix" = true }] or_vec(operand, imm)
      },
      ImmediateOp_BIC => {
          let operand : bits('datasize) = V_read(rd, datasize);
          result = $[overloaded { "name" = "&", "is_infix" = true }] and_vec(operand, not_vec(imm))
      }
    };
    $[setter] V_set(rd, datasize, result)
}

val decode_movi_advsimd_aarch64_instrs_vector_logical : (bitvector(5), bitvector(1), bitvector(1), bitvector(1), bitvector(1), bitvector(1), bitvector(4), bitvector(1), bitvector(1), bitvector(1), bitvector(1), bitvector(1)) -> unit

$[complete]
function decode_movi_advsimd_aarch64_instrs_vector_logical (Rd, h, g, f, e, d, cmode, c, b, a, op, Q) = {
    let 'rd = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rd);
    let 'datasize = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(Q, 0b1) then
      128
    else
      64;
    var operation : ImmediateOp = undefined_ImmediateOp();
    $[complete] match $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(cmode, op) {
      [0b0, _, _, 0b0, 0b0] => {
          operation = ImmediateOp_MOVI
      },
      [0b0, _, _, 0b0, 0b1] => {
          operation = ImmediateOp_MVNI
      },
      [0b0, _, _, 0b1, 0b0] => {
          operation = ImmediateOp_ORR
      },
      [0b0, _, _, 0b1, 0b1] => {
          operation = ImmediateOp_BIC
      },
      [0b1, 0b0, _, 0b0, 0b0] => {
          operation = ImmediateOp_MOVI
      },
      [0b1, 0b0, _, 0b0, 0b1] => {
          operation = ImmediateOp_MVNI
      },
      [0b1, 0b0, _, 0b1, 0b0] => {
          operation = ImmediateOp_ORR
      },
      [0b1, 0b0, _, 0b1, 0b1] => {
          operation = ImmediateOp_BIC
      },
      [0b1, 0b1, 0b0, _, 0b0] => {
          operation = ImmediateOp_MOVI
      },
      [0b1, 0b1, 0b0, _, 0b1] => {
          operation = ImmediateOp_MVNI
      },
      [0b1, 0b1, 0b1, 0b0, _] => {
          operation = ImmediateOp_MOVI
      },
      0b11110 => {
          operation = ImmediateOp_MOVI
      },
      _ : bitvector(5) => {
          if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(Q, 0b0) then {
              throw(Error_Undefined())
          };
          operation = ImmediateOp_MOVI
      }
    };
    let operation = operation;
    let imm64 : bits(64) = AdvSIMDExpandImm(op, cmode, $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(a, b), c), d), e), f), g), h));
    let imm : bits('datasize) = $[overloaded { "name" = "Replicate", "is_infix" = false }] replicate_bits(imm64, $[overloaded { "name" = "DIV", "is_infix" = false }] ediv_nat(datasize, 64));
    execute_aarch64_instrs_vector_logical(datasize, imm, operation, rd)
}

val execute_aarch64_instrs_branch_unconditional_register : forall ('m : Int) ('n : Int) ('pac : Bool) ('source_is_sp : Bool) ('use_key_a : Bool), (0 <= 'n & 'n <= 31 & 0 <= 'm & 'm <= 31).
  (BranchType, int('m), int('n), bool('pac), bool('source_is_sp), bool('use_key_a)) -> unit

$[complete]
function execute_aarch64_instrs_branch_unconditional_register (branch_type, m, n, pac, source_is_sp, use_key_a) = {
    var inst_type : GCSInstruction = undefined_GCSInstruction();
    var target : bits(64) = X_read(n, 64);
    let auth_then_branch : bool = true;
    if pac then {
        let modifier : bits(64) = if source_is_sp then SP_read() else
          X_read(m, 64);
        if use_key_a then {
            target = AuthIA(target, modifier, auth_then_branch)
        } else {
            target = AuthIB(target, modifier, auth_then_branch)
        }
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(branch_type, BranchType_RET), HaveGCS()), GCSPCREnabled(PSTATE.EL)) then {
        if not_bool(pac) then {
            inst_type = GCSInstType_PRET
        } else {
            if use_key_a then {
                inst_type = GCSInstType_PRETAA
            } else {
                inst_type = GCSInstType_PRETAB
            }
        };
        target = LoadCheckGCSRecord(target, inst_type);
        SetCurrentGCSPointer($[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(GetCurrentGCSPointer(), 8))
    };
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_any(branch_type, BranchType_INDCALL) then {
        if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveGCS(), GCSPCREnabled(PSTATE.EL)) then {
            AddGCSRecord($[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(PC_read(), 4))
        };
        $[setter] X_set(30, 64, $[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(PC_read(), 4))
    };
    $[complete] match branch_type {
      BranchType_INDIR => {
          if InGuardedPage then {
              if $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(n, 16), $[overloaded { "name" = "==", "is_infix" = true }] eq_int(n, 17)) then {
                  BTypeNext = 0b01
              } else {
                  BTypeNext = 0b11
              }
          } else {
              BTypeNext = 0b01
          }
      },
      BranchType_INDCALL => {
          BTypeNext = 0b10
      },
      BranchType_RET => {
          BTypeNext = 0b00
      },
      _ => ()
    };
    let branch_conditional : bool = false;
    BranchTo(target, branch_type, branch_conditional)
}

val decode_ret_aarch64_instrs_branch_unconditional_register : (bitvector(5), bitvector(5), bitvector(1), bitvector(1), bitvector(2), bitvector(1)) -> unit

$[complete]
function decode_ret_aarch64_instrs_branch_unconditional_register (Rm, Rn, M, A, op, Z) = {
    var n : range(0, 31) = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rn);
    var branch_type : BranchType = undefined_BranchType();
    let 'm = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rm);
    let pac : bool = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(A, 0b1);
    let use_key_a : bool = $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(M, 0b0);
    var source_is_sp : bool = $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(Z, 0b1), $[overloaded { "name" = "==", "is_infix" = true }] eq_int(m, 31));
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(not_bool(pac), $[overloaded { "name" = "!=", "is_infix" = true }] neq_int(m, 0)) then {
        throw(Error_Undefined())
    } else if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(pac, not_bool(HavePACExt())) then {
        throw(Error_Undefined())
    } else ();
    $[complete] match op {
      0b00 => {
          branch_type = BranchType_INDIR
      },
      0b01 => {
          branch_type = BranchType_INDCALL
      },
      0b10 => {
          branch_type = BranchType_RET
      },
      _ => {
          throw(Error_Undefined())
      }
    };
    let branch_type = branch_type;
    if pac then {
        if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(Z, 0b0), $[overloaded { "name" = "!=", "is_infix" = true }] neq_int(m, 31)) then {
            throw(Error_Undefined())
        };
        if $[overloaded { "name" = "==", "is_infix" = true }] eq_any(branch_type, BranchType_RET) then {
            if $[overloaded { "name" = "!=", "is_infix" = true }] neq_int(n, 31) then {
                throw(Error_Undefined())
            };
            n = 30;
            source_is_sp = true
        };
        ()
    };
    let 'n = n;
    execute_aarch64_instrs_branch_unconditional_register(branch_type, m, n, pac, source_is_sp, use_key_a)
}

val execute_aarch64_instrs_integer_ins_ext_extract_immediate : forall ('d : Int) ('datasize : Int) ('lsb : Int) ('m : Int) ('n : Int), (0 <= 'n & 'n <= 31 & 0 <= 'm & 'm <= 31 & 0 <= 'lsb & 'lsb <= 63 & 'datasize in {32, 64} & 0 <= 'd & 'd <= 31).
  (int('d), int('datasize), int('lsb), int('m), int('n)) -> unit

$[complete]
function execute_aarch64_instrs_integer_ins_ext_extract_immediate (d, datasize, lsb, m, n) = {
    let operand1 : bits('datasize) = X_read(n, datasize);
    let operand2 : bits('datasize) = X_read(m, datasize);
    let concat : bits(2 * 'datasize) = $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(operand1, operand2);
    assert(lt_int(sub_atom(add_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(lsb), $[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize)), 1), mult_atom(2, $[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize))), "gen/instrs64_bridge.sail:9603.59-9603.60");
    let result : bits('datasize) = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(concat, $[overloaded { "name" = "-", "is_infix" = true }] sub_atom($[overloaded { "name" = "+", "is_infix" = true }] add_atom(lsb, datasize), 1), lsb);
    $[setter] X_set(d, datasize, result)
}

val decode_extr_aarch64_instrs_integer_ins_ext_extract_immediate : (bitvector(5), bitvector(5), bitvector(6), bitvector(5), bitvector(1), bitvector(1)) -> unit

$[complete]
function decode_extr_aarch64_instrs_integer_ins_ext_extract_immediate (Rd, Rn, imms, Rm, N, sf) = {
    let 'd = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rd);
    let 'n = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rn);
    let 'm = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rm);
    let 'datasize = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(sf, 0b1) then
      64
    else
      32;
    if $[overloaded { "name" = "!=", "is_infix" = true }] neq_bits(N, sf) then {
        throw(Error_Undefined())
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(sf, 0b0), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(imms, 5)], 0b1)) then {
        throw(Error_Undefined())
    };
    let 'lsb = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(imms);
    execute_aarch64_instrs_integer_ins_ext_extract_immediate(d, datasize, lsb, m, n)
}

val execute_aarch64_instrs_memory_pair_simdfp_post_idx : forall ('datasize : Int) ('n : Int) ('nontemporal : Bool) ('postindex : Bool) ('rt_unknown : Bool) ('t : Int) ('t2 : Int) ('tagchecked : Bool) ('wback : Bool), (0 <= 't2 & 't2 <= 31 & 0 <= 't & 't <= 31 & 0 <= 'n & 'n <= 31 & 'datasize in {32, 64, 128, 256}).
  (int('datasize), MemOp, int('n), bool('nontemporal), bitvector(64), bool('postindex), bool('rt_unknown), int('t), int('t2), bool('tagchecked), bool('wback)) -> unit

$[complete]
function execute_aarch64_instrs_memory_pair_simdfp_post_idx (datasize, memop, n, nontemporal, offset, postindex, rt_unknown, t, t2, tagchecked, wback) = {
    CheckFPEnabled64();
    var address : bits(64) = undefined_bitvector(64);
    var data1 : bits('datasize) = undefined_bitvector($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize));
    var data2 : bits('datasize) = undefined_bitvector($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize));
    let 'dbytes = $[overloaded { "name" = "DIV", "is_infix" = false }] ediv_nat(datasize, 8);
    let accdesc : AccessDescriptor = CreateAccDescASIMD(memop, nontemporal, tagchecked);
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_int(n, 31) then {
        CheckSPAlignment();
        address = SP_read()
    } else {
        address = X_read(n, 64)
    };
    if not_bool(postindex) then {
        address = $[overloaded { "name" = "+", "is_infix" = true }] add_bits(address, offset)
    };
    $[complete] match memop {
      MemOp_STORE => {
          assert(or_bool(or_bool(or_bool(or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize), 8), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize), 16)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize), 32)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize), 64)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize), 128)), "gen/instrs64_bridge.sail:27208.62-27208.63");
          let data1 : bits('datasize) = V_read(t, datasize);
          let data2 : bits('datasize) = V_read(t2, datasize);
          $[setter] Mem_set($[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(address, 0), dbytes, accdesc, data1);
          $[setter] Mem_set($[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(address, dbytes), dbytes, accdesc, data2)
      },
      MemOp_LOAD => {
          data1 : bits('datasize) = Mem_read($[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(address, 0), dbytes, accdesc);
          data2 : bits('datasize) = Mem_read($[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(address, dbytes), dbytes, accdesc);
          if rt_unknown then {
              data1 = __UNKNOWN_bits(datasize);
              data2 = __UNKNOWN_bits(datasize)
          };
          assert(or_bool(or_bool(or_bool(or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize), 8), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize), 16)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize), 32)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize), 64)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize), 128)), "gen/instrs64_bridge.sail:27221.62-27221.63");
          $[setter] V_set(t, datasize, data1);
          $[setter] V_set(t2, datasize, data2)
      },
      _ => ()
    };
    if wback then {
        if postindex then {
            address = $[overloaded { "name" = "+", "is_infix" = true }] add_bits(address, offset)
        };
        if $[overloaded { "name" = "==", "is_infix" = true }] eq_int(n, 31) then {
            $[setter] SP_set(address)
        } else {
            $[setter] X_set(n, 64, address)
        }
    };
    if SPESampleInFlight then {
        SPESampleSIMDFPLoadStore()
    };
    ()
}

val decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset : (bitvector(5), bitvector(5), bitvector(5), bitvector(7), bitvector(1), bitvector(2)) -> unit

$[complete]
function decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset (Rt, Rn, Rt2, imm7, L, opc) = {
    let wback : bool = false;
    let postindex : bool = false;
    let 'n = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rn);
    let 't = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rt);
    let 't2 = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rt2);
    let nontemporal : bool = false;
    let memop : MemOp = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(L, 0b1) then
      MemOp_LOAD
    else
      MemOp_STORE;
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(opc, 0b11) then {
        throw(Error_Undefined())
    };
    let 'scale = $[overloaded { "name" = "+", "is_infix" = true }] add_atom(2, $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(opc));
    let 'datasize = $[overloaded { "name" = "<<", "is_infix" = true }] _shl_int(8, scale);
    let offset : bits(64) = $[overloaded { "name" = "LSL", "is_infix" = false }] sail_shiftleft($[overloaded { "name" = "SignExtend", "is_infix" = false }] SignExtend0(imm7, 64), scale);
    let tagchecked : bool = $[overloaded { "name" = "|", "is_infix" = true }] or_bool(wback, $[overloaded { "name" = "!=", "is_infix" = true }] neq_int(n, 31));
    var rt_unknown : bool = false;
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(memop, MemOp_LOAD), $[overloaded { "name" = "==", "is_infix" = true }] eq_int(t, t2)) then {
        let c : Constraint = ConstrainUnpredictable(Unpredictable_LDPOVERLAP);
        assert($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_UNKNOWN), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_UNDEF), $[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_NOP))), "gen/instrs64_bridge.sail:27347.84-27347.85");
        $[complete] match c {
          Constraint_UNKNOWN => {
              rt_unknown = true
          },
          Constraint_UNDEF => {
              throw(Error_Undefined())
          },
          Constraint_NOP => {
              EndOfInstruction()
          },
          _ => ()
        }
    };
    assert(or_bool(or_bool(or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize), 32), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize), 64)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize), 128)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize), 256)), "gen/instrs64_bridge.sail:27361.54-27361.55");
    execute_aarch64_instrs_memory_pair_simdfp_post_idx(datasize, memop, n, nontemporal, offset, postindex, rt_unknown, t, t2, tagchecked, wback)
}

val decode_stp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset : (bitvector(5), bitvector(5), bitvector(5), bitvector(7), bitvector(1), bitvector(2)) -> unit

$[complete]
function decode_stp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset (Rt, Rn, Rt2, imm7, L, opc) = {
    let wback : bool = false;
    let postindex : bool = false;
    let 'n = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rn);
    let 't = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rt);
    let 't2 = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rt2);
    let nontemporal : bool = false;
    let memop : MemOp = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(L, 0b1) then
      MemOp_LOAD
    else
      MemOp_STORE;
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(opc, 0b11) then {
        throw(Error_Undefined())
    };
    let 'scale = $[overloaded { "name" = "+", "is_infix" = true }] add_atom(2, $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(opc));
    let 'datasize = $[overloaded { "name" = "<<", "is_infix" = true }] _shl_int(8, scale);
    let offset : bits(64) = $[overloaded { "name" = "LSL", "is_infix" = false }] sail_shiftleft($[overloaded { "name" = "SignExtend", "is_infix" = false }] SignExtend0(imm7, 64), scale);
    let tagchecked : bool = $[overloaded { "name" = "|", "is_infix" = true }] or_bool(wback, $[overloaded { "name" = "!=", "is_infix" = true }] neq_int(n, 31));
    var rt_unknown : bool = false;
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(memop, MemOp_LOAD), $[overloaded { "name" = "==", "is_infix" = true }] eq_int(t, t2)) then {
        let c : Constraint = ConstrainUnpredictable(Unpredictable_LDPOVERLAP);
        assert($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_UNKNOWN), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_UNDEF), $[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_NOP))), "gen/instrs64_bridge.sail:27480.84-27480.85");
        $[complete] match c {
          Constraint_UNKNOWN => {
              rt_unknown = true
          },
          Constraint_UNDEF => {
              throw(Error_Undefined())
          },
          Constraint_NOP => {
              EndOfInstruction()
          },
          _ => ()
        }
    };
    assert(or_bool(or_bool(or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize), 32), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize), 64)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize), 128)), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize), 256)), "gen/instrs64_bridge.sail:27494.54-27494.55");
    execute_aarch64_instrs_memory_pair_simdfp_post_idx(datasize, memop, n, nontemporal, offset, postindex, rt_unknown, t, t2, tagchecked, wback)
}

val execute_aarch64_instrs_memory_pair_general_post_idx : forall ('datasize : Int) ('is_signed : Bool) ('n : Int) ('nontemporal : Bool) ('postindex : Bool) ('rt_unknown : Bool) ('t : Int) ('t2 : Int) ('tagchecked : Bool) ('wb_unknown : Bool) ('wback : Bool), (0 <= 't2 & 't2 <= 31 & 0 <= 't & 't <= 31 & 0 <= 'n & 'n <= 31 & 'datasize in {32, 64}).
  (int('datasize), MemOp, int('n), bool('nontemporal), bitvector(64), bool('postindex), bool('rt_unknown), bool('is_signed), int('t), int('t2), bool('tagchecked), bool('wb_unknown), bool('wback)) -> unit

$[complete]
function execute_aarch64_instrs_memory_pair_general_post_idx (datasize, memop, n, nontemporal, offset, postindex, rt_unknown, is_signed, t, t2, tagchecked, wb_unknown, wback) = {
    var address : bits(64) = undefined_bitvector(64);
    var data1 : bits('datasize) = undefined_bitvector($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize));
    var data2 : bits('datasize) = undefined_bitvector($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize));
    let 'dbytes = $[overloaded { "name" = "DIV", "is_infix" = false }] ediv_nat(datasize, 8);
    let privileged : bool = $[overloaded { "name" = "!=", "is_infix" = true }] neq_bits(PSTATE.EL, EL0);
    let accdesc : AccessDescriptor = CreateAccDescGPR(memop, nontemporal, privileged, tagchecked);
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_int(n, 31) then {
        CheckSPAlignment();
        address = SP_read()
    } else {
        address = X_read(n, 64)
    };
    if not_bool(postindex) then {
        address = $[overloaded { "name" = "+", "is_infix" = true }] add_bits(address, offset)
    };
    $[complete] match memop {
      MemOp_STORE => {
          if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(rt_unknown, $[overloaded { "name" = "==", "is_infix" = true }] eq_int(t, n)) then {
              data1 = __UNKNOWN_bits(datasize)
          } else {
              data1 = X_read(t, datasize)
          };
          if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(rt_unknown, $[overloaded { "name" = "==", "is_infix" = true }] eq_int(t2, n)) then {
              data2 = __UNKNOWN_bits(datasize)
          } else {
              data2 = X_read(t2, datasize)
          };
          if HaveLSE2Ext() then {
              var full_data : bits(2 * 'datasize) = undefined_bitvector(mult_atom(2, $[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize)));
              if BigEndian(accdesc.acctype) then {
                  full_data = $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(data1, data2)
              } else {
                  full_data = $[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(data2, data1)
              };
              let ispair : bool = true;
              $[setter] Mem_set__1(address, $[overloaded { "name" = "*", "is_infix" = true }] mult_atom(2, dbytes), accdesc, ispair, full_data)
          } else {
              $[setter] Mem_set($[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(address, 0), dbytes, accdesc, data1);
              $[setter] Mem_set($[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(address, dbytes), dbytes, accdesc, data2)
          }
      },
      MemOp_LOAD => {
          if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(HaveLSE2Ext(), not_bool(is_signed)) then {
              let ispair : bool = true;
              let full_data : bits(2 * 'datasize) = Mem_read__1(address, $[overloaded { "name" = "*", "is_infix" = true }] mult_atom(2, dbytes), accdesc, ispair);
              if BigEndian(accdesc.acctype) then {
                  data2 = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(full_data, $[overloaded { "name" = "-", "is_infix" = true }] sub_atom(datasize, 1), 0);
                  data1 = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(full_data, $[overloaded { "name" = "-", "is_infix" = true }] sub_atom($[overloaded { "name" = "*", "is_infix" = true }] mult_atom(2, datasize), 1), datasize)
              } else {
                  data1 = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(full_data, $[overloaded { "name" = "-", "is_infix" = true }] sub_atom(datasize, 1), 0);
                  data2 = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(full_data, $[overloaded { "name" = "-", "is_infix" = true }] sub_atom($[overloaded { "name" = "*", "is_infix" = true }] mult_atom(2, datasize), 1), datasize)
              }
          } else {
              data1 = Mem_read($[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(address, 0), dbytes, accdesc);
              data2 = Mem_read($[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(address, dbytes), dbytes, accdesc)
          };
          if rt_unknown then {
              data1 = __UNKNOWN_bits(datasize);
              data2 = __UNKNOWN_bits(datasize)
          };
          if is_signed then {
              $[setter] X_set(t, 64, $[overloaded { "name" = "SignExtend", "is_infix" = false }] SignExtend0(data1, 64));
              $[setter] X_set(t2, 64, $[overloaded { "name" = "SignExtend", "is_infix" = false }] SignExtend0(data2, 64))
          } else {
              $[setter] X_set(t, datasize, data1);
              $[setter] X_set(t2, datasize, data2)
          }
      },
      _ => ()
    };
    if wback then {
        if wb_unknown then {
            address = __UNKNOWN_bits(64)
        } else if postindex then {
            address = $[overloaded { "name" = "+", "is_infix" = true }] add_bits(address, offset)
        } else ();
        if $[overloaded { "name" = "==", "is_infix" = true }] eq_int(n, 31) then {
            $[setter] SP_set(address)
        } else {
            $[setter] X_set(n, 64, address)
        }
    };
    if SPESampleInFlight then {
        SPESampleGeneralPurposeLoadStore()
    };
    ()
}

val decode_ldp_gen_aarch64_instrs_memory_pair_general_offset : (bitvector(5), bitvector(5), bitvector(5), bitvector(7), bitvector(1), bitvector(2)) -> unit

$[complete]
function decode_ldp_gen_aarch64_instrs_memory_pair_general_offset (Rt, Rn, Rt2, imm7, L, opc) = {
    var wback : bool = false;
    let postindex : bool = false;
    let 'n = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rn);
    let 't = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rt);
    let 't2 = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rt2);
    let nontemporal : bool = false;
    let memop : MemOp = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(L, 0b1) then
      MemOp_LOAD
    else
      MemOp_STORE;
    if $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(L, [$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(opc, 0)]), 0b01), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(opc, 0b11)) then {
        throw(Error_Undefined())
    };
    let is_signed : bool = $[overloaded { "name" = "!=", "is_infix" = true }] neq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(opc, 0)], 0b0);
    let 'scale = $[overloaded { "name" = "+", "is_infix" = true }] add_atom(2, $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(opc, 1)]));
    let 'datasize = $[overloaded { "name" = "<<", "is_infix" = true }] _shl8(8, scale);
    let offset : bits(64) = $[overloaded { "name" = "LSL", "is_infix" = false }] sail_shiftleft($[overloaded { "name" = "SignExtend", "is_infix" = false }] SignExtend0(imm7, 64), scale);
    let tagchecked : bool = $[overloaded { "name" = "|", "is_infix" = true }] or_bool(wback, $[overloaded { "name" = "!=", "is_infix" = true }] neq_int(n, 31));
    var rt_unknown : bool = false;
    var wb_unknown : bool = false;
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(memop, MemOp_LOAD), wback), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(t, n), $[overloaded { "name" = "==", "is_infix" = true }] eq_int(t2, n))), $[overloaded { "name" = "!=", "is_infix" = true }] neq_int(n, 31)) then {
        let c : Constraint = ConstrainUnpredictable(Unpredictable_WBOVERLAPLD);
        assert($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_WBSUPPRESS), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_UNKNOWN), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_UNDEF), $[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_NOP)))), "gen/instrs64_bridge.sail:27788.113-27788.114");
        $[complete] match c {
          Constraint_WBSUPPRESS => {
              wback = false
          },
          Constraint_UNKNOWN => {
              wb_unknown = true
          },
          Constraint_UNDEF => {
              throw(Error_Undefined())
          },
          Constraint_NOP => {
              EndOfInstruction()
          },
          _ => ()
        }
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(memop, MemOp_STORE), wback), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(t, n), $[overloaded { "name" = "==", "is_infix" = true }] eq_int(t2, n))), $[overloaded { "name" = "!=", "is_infix" = true }] neq_int(n, 31)) then {
        let c : Constraint = ConstrainUnpredictable(Unpredictable_WBOVERLAPST);
        assert($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_NONE), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_UNKNOWN), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_UNDEF), $[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_NOP)))), "gen/instrs64_bridge.sail:27807.107-27807.108");
        $[complete] match c {
          Constraint_NONE => {
              rt_unknown = false
          },
          Constraint_UNKNOWN => {
              rt_unknown = true
          },
          Constraint_UNDEF => {
              throw(Error_Undefined())
          },
          Constraint_NOP => {
              EndOfInstruction()
          },
          _ => ()
        }
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(memop, MemOp_LOAD), $[overloaded { "name" = "==", "is_infix" = true }] eq_int(t, t2)) then {
        let c : Constraint = ConstrainUnpredictable(Unpredictable_LDPOVERLAP);
        assert($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_UNKNOWN), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_UNDEF), $[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_NOP))), "gen/instrs64_bridge.sail:27826.84-27826.85");
        $[complete] match c {
          Constraint_UNKNOWN => {
              rt_unknown = true
          },
          Constraint_UNDEF => {
              throw(Error_Undefined())
          },
          Constraint_NOP => {
              EndOfInstruction()
          },
          _ => ()
        }
    };
    assert(or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize), 32), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize), 64)), "gen/instrs64_bridge.sail:27840.44-27840.45");
    execute_aarch64_instrs_memory_pair_general_post_idx(datasize, memop, n, nontemporal, offset, postindex, rt_unknown, is_signed, t, t2, tagchecked, wb_unknown, wback)
}

val decode_stp_gen_aarch64_instrs_memory_pair_general_offset : (bitvector(5), bitvector(5), bitvector(5), bitvector(7), bitvector(1), bitvector(2)) -> unit

$[complete]
function decode_stp_gen_aarch64_instrs_memory_pair_general_offset (Rt, Rn, Rt2, imm7, L, opc) = {
    var wback : bool = false;
    let postindex : bool = false;
    let 'n = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rn);
    let 't = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rt);
    let 't2 = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rt2);
    let nontemporal : bool = false;
    let memop : MemOp = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(L, 0b1) then
      MemOp_LOAD
    else
      MemOp_STORE;
    if $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits($[overloaded { "name" = "append", "is_infix" = false }] bitvector_concat(L, [$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(opc, 0)]), 0b01), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(opc, 0b11)) then {
        throw(Error_Undefined())
    };
    let is_signed : bool = $[overloaded { "name" = "!=", "is_infix" = true }] neq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(opc, 0)], 0b0);
    let 'scale = $[overloaded { "name" = "+", "is_infix" = true }] add_atom(2, $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(opc, 1)]));
    let 'datasize = $[overloaded { "name" = "<<", "is_infix" = true }] _shl8(8, scale);
    let offset : bits(64) = $[overloaded { "name" = "LSL", "is_infix" = false }] sail_shiftleft($[overloaded { "name" = "SignExtend", "is_infix" = false }] SignExtend0(imm7, 64), scale);
    let tagchecked : bool = $[overloaded { "name" = "|", "is_infix" = true }] or_bool(wback, $[overloaded { "name" = "!=", "is_infix" = true }] neq_int(n, 31));
    var rt_unknown : bool = false;
    var wb_unknown : bool = false;
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(memop, MemOp_LOAD), wback), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(t, n), $[overloaded { "name" = "==", "is_infix" = true }] eq_int(t2, n))), $[overloaded { "name" = "!=", "is_infix" = true }] neq_int(n, 31)) then {
        let c : Constraint = ConstrainUnpredictable(Unpredictable_WBOVERLAPLD);
        assert($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_WBSUPPRESS), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_UNKNOWN), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_UNDEF), $[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_NOP)))), "gen/instrs64_bridge.sail:28287.113-28287.114");
        $[complete] match c {
          Constraint_WBSUPPRESS => {
              wback = false
          },
          Constraint_UNKNOWN => {
              wb_unknown = true
          },
          Constraint_UNDEF => {
              throw(Error_Undefined())
          },
          Constraint_NOP => {
              EndOfInstruction()
          },
          _ => ()
        }
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(memop, MemOp_STORE), wback), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int(t, n), $[overloaded { "name" = "==", "is_infix" = true }] eq_int(t2, n))), $[overloaded { "name" = "!=", "is_infix" = true }] neq_int(n, 31)) then {
        let c : Constraint = ConstrainUnpredictable(Unpredictable_WBOVERLAPST);
        assert($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_NONE), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_UNKNOWN), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_UNDEF), $[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_NOP)))), "gen/instrs64_bridge.sail:28306.107-28306.108");
        $[complete] match c {
          Constraint_NONE => {
              rt_unknown = false
          },
          Constraint_UNKNOWN => {
              rt_unknown = true
          },
          Constraint_UNDEF => {
              throw(Error_Undefined())
          },
          Constraint_NOP => {
              EndOfInstruction()
          },
          _ => ()
        }
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(memop, MemOp_LOAD), $[overloaded { "name" = "==", "is_infix" = true }] eq_int(t, t2)) then {
        let c : Constraint = ConstrainUnpredictable(Unpredictable_LDPOVERLAP);
        assert($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_UNKNOWN), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_UNDEF), $[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_NOP))), "gen/instrs64_bridge.sail:28325.84-28325.85");
        $[complete] match c {
          Constraint_UNKNOWN => {
              rt_unknown = true
          },
          Constraint_UNDEF => {
              throw(Error_Undefined())
          },
          Constraint_NOP => {
              EndOfInstruction()
          },
          _ => ()
        }
    };
    assert(or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize), 32), $[overloaded { "name" = "==", "is_infix" = true }] eq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize), 64)), "gen/instrs64_bridge.sail:28339.44-28339.45");
    execute_aarch64_instrs_memory_pair_general_post_idx(datasize, memop, n, nontemporal, offset, postindex, rt_unknown, is_signed, t, t2, tagchecked, wb_unknown, wback)
}

val execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx : forall ('datasize : Int) ('is_signed : Bool) ('n : Int) ('nontemporal : Bool) ('postindex : Bool) ('regsize : Int) ('rt_unknown : Bool) ('t : Int) ('tagchecked : Bool) ('wb_unknown : Bool) ('wback : Bool), (0 <= 't & 't <= 31 & 'regsize in {32, 64} & 0 <= 'n & 'n <= 31 & 'datasize in {8, 16, 32, 64}).
  (int('datasize), MemOp, int('n), bool('nontemporal), bitvector(64), bool('postindex), int('regsize), bool('rt_unknown), bool('is_signed), int('t), bool('tagchecked), bool('wb_unknown), bool('wback)) -> unit

$[complete]
function execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (datasize, memop, n, nontemporal, offset, postindex, regsize, rt_unknown, is_signed, t, tagchecked, wb_unknown, wback) = {
    var address : bits(64) = undefined_bitvector(64);
    var data : bits('datasize) = undefined_bitvector($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize));
    let privileged : bool = $[overloaded { "name" = "!=", "is_infix" = true }] neq_bits(PSTATE.EL, EL0);
    let accdesc : AccessDescriptor = CreateAccDescGPR(memop, nontemporal, privileged, tagchecked);
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_int(n, 31) then {
        if $[overloaded { "name" = "!=", "is_infix" = true }] neq_any(memop, MemOp_PREFETCH) then {
            CheckSPAlignment()
        };
        address = SP_read()
    } else {
        address = X_read(n, 64)
    };
    if not_bool(postindex) then {
        address = $[overloaded { "name" = "+", "is_infix" = true }] add_bits(address, offset)
    };
    $[complete] match memop {
      MemOp_STORE => {
          if rt_unknown then {
              data = __UNKNOWN_bits(datasize)
          } else {
              data = X_read(t, datasize)
          };
          if not_bool(wback) then {
              AArch64_SetLSInstructionSyndrome($[overloaded { "name" = "DIV", "is_infix" = false }] ediv_nat(datasize, 8), false, t, $[overloaded { "name" = "==", "is_infix" = true }] eq_int(regsize, 64), false)
          };
          $[setter] Mem_set(address, $[overloaded { "name" = "DIV", "is_infix" = false }] ediv_nat(datasize, 8), accdesc, data)
      },
      MemOp_LOAD => {
          if not_bool(wback) then {
              AArch64_SetLSInstructionSyndrome($[overloaded { "name" = "DIV", "is_infix" = false }] ediv_nat(datasize, 8), is_signed, t, $[overloaded { "name" = "==", "is_infix" = true }] eq_int(regsize, 64), false)
          };
          let data : bits('datasize) = Mem_read(address, $[overloaded { "name" = "DIV", "is_infix" = false }] ediv_nat(datasize, 8), accdesc);
          if is_signed then {
              assert(and_bool(gt_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize), 0), gteq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(regsize), $[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize))), "gen/instrs64_bridge.sail:28758.72-28758.73");
              $[setter] X_set(t, regsize, $[overloaded { "name" = "SignExtend", "is_infix" = false }] SignExtend0(data, regsize))
          } else {
              assert(and_bool(gteq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize), 0), gteq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(regsize), $[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize))), "gen/instrs64_bridge.sail:28761.73-28761.74");
              $[setter] X_set(t, regsize, $[overloaded { "name" = "ZeroExtend", "is_infix" = false }] ZeroExtend0(data, regsize))
          }
      },
      MemOp_PREFETCH => {
          Prefetch(address, $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] integer_subrange(t, 4, 0))
      }
    };
    if wback then {
        if wb_unknown then {
            address = __UNKNOWN_bits(64)
        } else if postindex then {
            address = $[overloaded { "name" = "+", "is_infix" = true }] add_bits(address, offset)
        } else ();
        if $[overloaded { "name" = "==", "is_infix" = true }] eq_int(n, 31) then {
            $[setter] SP_set(address)
        } else {
            $[setter] X_set(n, 64, address)
        }
    };
    if SPESampleInFlight then {
        SPESampleGeneralPurposeLoadStore()
    };
    ()
}

val decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned : (bitvector(5), bitvector(5), bitvector(12), bitvector(2), bitvector(2)) -> unit

$[complete]
function decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned (Rt, Rn, imm12, opc, size) = {
    var wback : bool = false;
    let postindex : bool = false;
    let 'scale = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(size);
    let offset : bits(64) = $[overloaded { "name" = "LSL", "is_infix" = false }] sail_shiftleft($[overloaded { "name" = "ZeroExtend", "is_infix" = false }] ZeroExtend0(imm12, 64), scale);
    let 'n = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rn);
    let 't = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rt);
    let nontemporal : bool = false;
    var memop : MemOp = undefined_MemOp();
    var is_signed : bool = undefined_bool();
    var regsize : {32, 64} = 32;
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(opc, 1)], 0b0) then {
        memop = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(opc, 0)], 0b1) then
          MemOp_LOAD
        else
          MemOp_STORE;
        regsize = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(size, 0b11) then
          64
        else
          32;
        is_signed = false
    } else {
        if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(size, 0b11) then {
            throw(Error_Undefined())
        } else {
            memop = MemOp_LOAD;
            if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(size, 0b10), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(opc, 0)], 0b1)) then {
                throw(Error_Undefined())
            };
            regsize = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(opc, 0)], 0b1) then
              32
            else
              64;
            is_signed = true
        }
    };
    let 'regsize = regsize;
    let 'datasize = $[overloaded { "name" = "<<", "is_infix" = true }] _shl8(8, scale);
    let tagchecked : bool = $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "!=", "is_infix" = true }] neq_any(memop, MemOp_PREFETCH), $[overloaded { "name" = "|", "is_infix" = true }] or_bool(wback, $[overloaded { "name" = "!=", "is_infix" = true }] neq_int(n, 31)));
    var wb_unknown : bool = false;
    var rt_unknown : bool = false;
    var c : Constraint = undefined_Constraint();
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(memop, MemOp_LOAD), wback), $[overloaded { "name" = "==", "is_infix" = true }] eq_int(n, t)), $[overloaded { "name" = "!=", "is_infix" = true }] neq_int(n, 31)) then {
        c = ConstrainUnpredictable(Unpredictable_WBOVERLAPLD);
        assert($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_WBSUPPRESS), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_UNKNOWN), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_UNDEF), $[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_NOP)))), "gen/instrs64_bridge.sail:28984.113-28984.114");
        $[complete] match c {
          Constraint_WBSUPPRESS => {
              wback = false
          },
          Constraint_UNKNOWN => {
              wb_unknown = true
          },
          Constraint_UNDEF => {
              throw(Error_Undefined())
          },
          Constraint_NOP => {
              EndOfInstruction()
          },
          _ => ()
        }
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(memop, MemOp_STORE), wback), $[overloaded { "name" = "==", "is_infix" = true }] eq_int(n, t)), $[overloaded { "name" = "!=", "is_infix" = true }] neq_int(n, 31)) then {
        let c : Constraint = ConstrainUnpredictable(Unpredictable_WBOVERLAPST);
        assert($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_NONE), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_UNKNOWN), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_UNDEF), $[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_NOP)))), "gen/instrs64_bridge.sail:29003.107-29003.108");
        $[complete] match c {
          Constraint_NONE => {
              rt_unknown = false
          },
          Constraint_UNKNOWN => {
              rt_unknown = true
          },
          Constraint_UNDEF => {
              throw(Error_Undefined())
          },
          Constraint_NOP => {
              EndOfInstruction()
          },
          _ => ()
        }
    };
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx(datasize, memop, n, nontemporal, offset, postindex, regsize, rt_unknown, is_signed, t, tagchecked, wb_unknown, wback)
}

val decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned : (bitvector(5), bitvector(5), bitvector(12), bitvector(2), bitvector(2)) -> unit

$[complete]
function decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned (Rt, Rn, imm12, opc, size) = {
    var wback : bool = false;
    let postindex : bool = false;
    let 'scale = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(size);
    let offset : bits(64) = $[overloaded { "name" = "LSL", "is_infix" = false }] sail_shiftleft($[overloaded { "name" = "ZeroExtend", "is_infix" = false }] ZeroExtend0(imm12, 64), scale);
    let 'n = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rn);
    let 't = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rt);
    let nontemporal : bool = false;
    var memop : MemOp = undefined_MemOp();
    var is_signed : bool = undefined_bool();
    var regsize : {32, 64} = 32;
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(opc, 1)], 0b0) then {
        memop = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(opc, 0)], 0b1) then
          MemOp_LOAD
        else
          MemOp_STORE;
        regsize = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(size, 0b11) then
          64
        else
          32;
        is_signed = false
    } else {
        if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(size, 0b11) then {
            throw(Error_Undefined())
        } else {
            memop = MemOp_LOAD;
            if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(size, 0b10), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(opc, 0)], 0b1)) then {
                throw(Error_Undefined())
            };
            regsize = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(opc, 0)], 0b1) then
              32
            else
              64;
            is_signed = true
        }
    };
    let 'regsize = regsize;
    let 'datasize = $[overloaded { "name" = "<<", "is_infix" = true }] _shl8(8, scale);
    let tagchecked : bool = $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "!=", "is_infix" = true }] neq_any(memop, MemOp_PREFETCH), $[overloaded { "name" = "|", "is_infix" = true }] or_bool(wback, $[overloaded { "name" = "!=", "is_infix" = true }] neq_int(n, 31)));
    var wb_unknown : bool = false;
    var rt_unknown : bool = false;
    var c : Constraint = undefined_Constraint();
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(memop, MemOp_LOAD), wback), $[overloaded { "name" = "==", "is_infix" = true }] eq_int(n, t)), $[overloaded { "name" = "!=", "is_infix" = true }] neq_int(n, 31)) then {
        c = ConstrainUnpredictable(Unpredictable_WBOVERLAPLD);
        assert($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_WBSUPPRESS), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_UNKNOWN), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_UNDEF), $[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_NOP)))), "gen/instrs64_bridge.sail:30430.113-30430.114");
        $[complete] match c {
          Constraint_WBSUPPRESS => {
              wback = false
          },
          Constraint_UNKNOWN => {
              wb_unknown = true
          },
          Constraint_UNDEF => {
              throw(Error_Undefined())
          },
          Constraint_NOP => {
              EndOfInstruction()
          },
          _ => ()
        }
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(memop, MemOp_STORE), wback), $[overloaded { "name" = "==", "is_infix" = true }] eq_int(n, t)), $[overloaded { "name" = "!=", "is_infix" = true }] neq_int(n, 31)) then {
        let c : Constraint = ConstrainUnpredictable(Unpredictable_WBOVERLAPST);
        assert($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_NONE), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_UNKNOWN), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_UNDEF), $[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_NOP)))), "gen/instrs64_bridge.sail:30449.107-30449.108");
        $[complete] match c {
          Constraint_NONE => {
              rt_unknown = false
          },
          Constraint_UNKNOWN => {
              rt_unknown = true
          },
          Constraint_UNDEF => {
              throw(Error_Undefined())
          },
          Constraint_NOP => {
              EndOfInstruction()
          },
          _ => ()
        }
    };
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx(datasize, memop, n, nontemporal, offset, postindex, regsize, rt_unknown, is_signed, t, tagchecked, wb_unknown, wback)
}

val execute_aarch64_instrs_memory_single_general_register : forall ('datasize : Int) ('is_signed : Bool) ('m : Int) ('n : Int) ('nontemporal : Bool) ('postindex : Bool) ('regsize : Int) ('rt_unknown : Bool) ('shift : Int) ('t : Int) ('tagchecked : Bool) ('wb_unknown : Bool) ('wback : Bool), (0 <= 't & 't <= 31 & 'shift in {0, 1, 2, 3} & 'regsize in {32, 64} & 0 <= 'n & 'n <= 31 & 0 <= 'm & 'm <= 31 & 'datasize in {8, 16, 32, 64}).
  (int('datasize), ExtendType, int('m), MemOp, int('n), bool('nontemporal), bool('postindex), int('regsize), bool('rt_unknown), int('shift), bool('is_signed), int('t), bool('tagchecked), bool('wb_unknown), bool('wback)) -> unit

$[complete]
function execute_aarch64_instrs_memory_single_general_register (datasize, extend_type, m, memop, n, nontemporal, postindex, regsize, rt_unknown, shift, is_signed, t, tagchecked, wb_unknown, wback) = {
    let offset : bits(64) = ExtendReg(m, extend_type, shift, 64);
    var address : bits(64) = undefined_bitvector(64);
    var data : bits('datasize) = undefined_bitvector($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize));
    let privileged : bool = $[overloaded { "name" = "!=", "is_infix" = true }] neq_bits(PSTATE.EL, EL0);
    let accdesc : AccessDescriptor = CreateAccDescGPR(memop, nontemporal, privileged, tagchecked);
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_int(n, 31) then {
        if $[overloaded { "name" = "!=", "is_infix" = true }] neq_any(memop, MemOp_PREFETCH) then {
            CheckSPAlignment()
        };
        address = SP_read()
    } else {
        address = X_read(n, 64)
    };
    if not_bool(postindex) then {
        address = $[overloaded { "name" = "+", "is_infix" = true }] add_bits(address, offset)
    };
    $[complete] match memop {
      MemOp_STORE => {
          if rt_unknown then {
              data = __UNKNOWN_bits(datasize)
          } else {
              data = X_read(t, datasize)
          };
          if not_bool(wback) then {
              AArch64_SetLSInstructionSyndrome($[overloaded { "name" = "DIV", "is_infix" = false }] ediv_nat(datasize, 8), false, t, $[overloaded { "name" = "==", "is_infix" = true }] eq_int(regsize, 64), false)
          };
          $[setter] Mem_set(address, $[overloaded { "name" = "DIV", "is_infix" = false }] ediv_nat(datasize, 8), accdesc, data)
      },
      MemOp_LOAD => {
          if not_bool(wback) then {
              AArch64_SetLSInstructionSyndrome($[overloaded { "name" = "DIV", "is_infix" = false }] ediv_nat(datasize, 8), is_signed, t, $[overloaded { "name" = "==", "is_infix" = true }] eq_int(regsize, 64), false)
          };
          let data : bits('datasize) = Mem_read(address, $[overloaded { "name" = "DIV", "is_infix" = false }] ediv_nat(datasize, 8), accdesc);
          if is_signed then {
              assert(and_bool(gt_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize), 0), gteq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(regsize), $[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize))), "gen/instrs64_bridge.sail:30998.72-30998.73");
              $[setter] X_set(t, regsize, $[overloaded { "name" = "SignExtend", "is_infix" = false }] SignExtend0(data, regsize))
          } else {
              assert(and_bool(gteq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize), 0), gteq_int($[overloaded { "name" = "__size", "is_infix" = false }] __id(regsize), $[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize))), "gen/instrs64_bridge.sail:31001.73-31001.74");
              $[setter] X_set(t, regsize, $[overloaded { "name" = "ZeroExtend", "is_infix" = false }] ZeroExtend0(data, regsize))
          }
      },
      MemOp_PREFETCH => {
          Prefetch(address, $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] integer_subrange(t, 4, 0))
      }
    };
    if wback then {
        if wb_unknown then {
            address = __UNKNOWN_bits(64)
        } else if postindex then {
            address = $[overloaded { "name" = "+", "is_infix" = true }] add_bits(address, offset)
        } else ();
        if $[overloaded { "name" = "==", "is_infix" = true }] eq_int(n, 31) then {
            $[setter] SP_set(address)
        } else {
            $[setter] X_set(n, 64, address)
        }
    };
    if SPESampleInFlight then {
        SPESampleGeneralPurposeLoadStore()
    };
    ()
}

val decode_ldr_reg_gen_aarch64_instrs_memory_single_general_register : (bitvector(5), bitvector(5), bitvector(1), bitvector(3), bitvector(5), bitvector(2), bitvector(2)) -> unit

$[complete]
function decode_ldr_reg_gen_aarch64_instrs_memory_single_general_register (Rt, Rn, S, option_name, Rm, opc, size) = {
    var wback : bool = false;
    let postindex : bool = false;
    let 'scale = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(size);
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(option_name, 1)], 0b0) then {
        throw(Error_Undefined())
    };
    let extend_type : ExtendType = DecodeRegExtend(option_name);
    let 'shift = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(S, 0b1) then
      scale
    else
      0;
    let 'n = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rn);
    let 't = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rt);
    let 'm = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rm);
    let nontemporal : bool = false;
    var memop : MemOp = undefined_MemOp();
    var is_signed : bool = undefined_bool();
    var regsize : {32, 64} = 32;
    if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(opc, 1)], 0b0) then {
        memop = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(opc, 0)], 0b1) then
          MemOp_LOAD
        else
          MemOp_STORE;
        regsize = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(size, 0b11) then
          64
        else
          32;
        is_signed = false
    } else {
        if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(size, 0b11) then {
            memop = MemOp_PREFETCH;
            if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(opc, 0)], 0b1) then {
                throw(Error_Undefined())
            };
            ()
        } else {
            memop = MemOp_LOAD;
            if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_bits(size, 0b10), $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(opc, 0)], 0b1)) then {
                throw(Error_Undefined())
            };
            regsize = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits([$[overloaded { "name" = "vector_access", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, "]"] }] bitvector_access(opc, 0)], 0b1) then
              32
            else
              64;
            is_signed = true
        }
    };
    let 'regsize = regsize;
    let 'datasize = $[overloaded { "name" = "<<", "is_infix" = true }] _shl8(8, scale);
    let tagchecked : bool = $[overloaded { "name" = "!=", "is_infix" = true }] neq_any(memop, MemOp_PREFETCH);
    var wb_unknown : bool = false;
    var rt_unknown : bool = false;
    var c : Constraint = undefined_Constraint();
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(memop, MemOp_LOAD), wback), $[overloaded { "name" = "==", "is_infix" = true }] eq_int(n, t)), $[overloaded { "name" = "!=", "is_infix" = true }] neq_int(n, 31)) then {
        c = ConstrainUnpredictable(Unpredictable_WBOVERLAPLD);
        assert($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_WBSUPPRESS), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_UNKNOWN), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_UNDEF), $[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_NOP)))), "gen/instrs64_bridge.sail:31073.113-31073.114");
        $[complete] match c {
          Constraint_WBSUPPRESS => {
              wback = false
          },
          Constraint_UNKNOWN => {
              wb_unknown = true
          },
          Constraint_UNDEF => {
              throw(Error_Undefined())
          },
          Constraint_NOP => {
              EndOfInstruction()
          },
          _ => ()
        }
    };
    if $[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "&", "is_infix" = true }] and_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(memop, MemOp_STORE), wback), $[overloaded { "name" = "==", "is_infix" = true }] eq_int(n, t)), $[overloaded { "name" = "!=", "is_infix" = true }] neq_int(n, 31)) then {
        let c : Constraint = ConstrainUnpredictable(Unpredictable_WBOVERLAPST);
        assert($[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_NONE), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_UNKNOWN), $[overloaded { "name" = "|", "is_infix" = true }] or_bool($[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_UNDEF), $[overloaded { "name" = "==", "is_infix" = true }] eq_any(c, Constraint_NOP)))), "gen/instrs64_bridge.sail:31092.107-31092.108");
        $[complete] match c {
          Constraint_NONE => {
              rt_unknown = false
          },
          Constraint_UNKNOWN => {
              rt_unknown = true
          },
          Constraint_UNDEF => {
              throw(Error_Undefined())
          },
          Constraint_NOP => {
              EndOfInstruction()
          },
          _ => ()
        }
    };
    execute_aarch64_instrs_memory_single_general_register(datasize, extend_type, m, memop, n, nontemporal, postindex, regsize, rt_unknown, shift, is_signed, t, tagchecked, wb_unknown, wback)
}

val execute_aarch64_instrs_integer_arithmetic_rev : forall ('container_size : Int) ('d : Int) ('datasize : Int) ('n : Int), (0 <= 'n & 'n <= 31 & 'datasize in {32, 64} & 0 <= 'd & 'd <= 31 & 'container_size in {16, 32, 64}).
  (int('container_size), int('d), int('datasize), int('n)) -> unit

$[complete]
function execute_aarch64_instrs_integer_arithmetic_rev (container_size, d, datasize, n) = {
    let operand : bits('datasize) = X_read(n, datasize);
    var result : bits('datasize) = undefined_bitvector($[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize));
    let 'containers = $[overloaded { "name" = "DIV", "is_infix" = false }] ediv_nat(datasize, container_size);
    let 'elements_per_container = $[overloaded { "name" = "DIV", "is_infix" = false }] ediv_nat(container_size, 8);
    var index : int = 0;
    var rev_index : int = undefined_int();
    foreach (c
    from 0
    to $[overloaded { "name" = "-", "is_infix" = true }] sub_atom(containers, 1)
    by 1
    in inc) {
        rev_index = $[overloaded { "name" = "+", "is_infix" = true }] add_atom(index, $[overloaded { "name" = "*", "is_infix" = true }] mult_atom($[overloaded { "name" = "-", "is_infix" = true }] sub_atom(elements_per_container, 1), 8));
        foreach (e
        from 0
        to $[overloaded { "name" = "-", "is_infix" = true }] sub_atom(elements_per_container, 1)
        by 1
        in inc) {
            let 'rev_index = rev_index in
              {
                  let 'index = index;
                  assert(and_bool(lteq_int(0, $[overloaded { "name" = "__size", "is_infix" = false }] __id(rev_index)), lt_int(add_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(rev_index), 7), $[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize))), "gen/instrs64_bridge.sail:36272.83-36272.84");
                  assert(and_bool(lteq_int(0, $[overloaded { "name" = "__size", "is_infix" = false }] __id(index)), lt_int(add_atom($[overloaded { "name" = "__size", "is_infix" = false }] __id(index), 7), $[overloaded { "name" = "__size", "is_infix" = false }] __id(datasize))), "gen/instrs64_bridge.sail:36273.75-36273.76");
                  result[$[overloaded { "name" = "+", "is_infix" = true }] add_atom(rev_index, 7) .. rev_index] = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits(operand, $[overloaded { "name" = "+", "is_infix" = true }] add_atom(index, 7), index)
              };
            index = $[overloaded { "name" = "+", "is_infix" = true }] add_atom(index, 8);
            rev_index = $[overloaded { "name" = "-", "is_infix" = true }] sub_atom(rev_index, 8)
        }
    };
    $[setter] X_set(d, datasize, result)
}

val decode_rev_aarch64_instrs_integer_arithmetic_rev : (bitvector(5), bitvector(5), bitvector(2), bitvector(1)) -> unit

$[complete]
function decode_rev_aarch64_instrs_integer_arithmetic_rev (Rd, Rn, opc, sf) = {
    let 'd = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rd);
    let 'n = $[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(Rn);
    let 'datasize = if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(sf, 0b1) then
      64
    else
      32;
    var container_size : {16, 32, 64} = 16;
    $[complete] match opc {
      0b00 => {
          Unreachable()
      },
      0b01 => {
          container_size = 16
      },
      0b10 => {
          container_size = 32
      },
      _ : bitvector(2) => {
          if $[overloaded { "name" = "==", "is_infix" = true }] eq_bits(sf, 0b0) then {
              throw(Error_Undefined())
          };
          container_size = 64
      }
    };
    let 'container_size = container_size;
    execute_aarch64_instrs_integer_arithmetic_rev(container_size, d, datasize, n)
}

val __DecodeA64_Reserved : (int, bitvector(32)) -> unit

$[complete]
function __DecodeA64_Reserved ((pc, ([0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1017)) = {
    throw(Error_Undefined())
}
and __DecodeA64_Reserved (_, _) = throw(Error_Undefined())

val __DecodeA64_SME : (int, bitvector(32)) -> unit

$[complete]
function __DecodeA64_SME (_, _) = throw(Error_Undefined())

val __DecodeA64_Unallocated1 : (int, bitvector(32)) -> unit

$[complete]
function __DecodeA64_Unallocated1 (_, _) = throw(Error_Undefined())

val __DecodeA64_SVE : (int, bitvector(32)) -> unit

$[complete]
function __DecodeA64_SVE (_, _) = throw(Error_Undefined())

val __DecodeA64_Unallocated2 : (int, bitvector(32)) -> unit

$[complete]
function __DecodeA64_Unallocated2 (_, _) = throw(Error_Undefined())

val __DecodeA64_DataProcImm : (int, bitvector(32)) -> unit

$[complete]
function __DecodeA64_DataProcImm ((pc, ([_, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 18)) = {
    SEE = 18;
    let Rd = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 0, 5);
    let Rn = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 5, 5);
    let imm12 = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 10, 12);
    let sh = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 22, 1);
    let S = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 29, 1);
    let op = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 30, 1);
    let sf = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 31, 1);
    decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate(Rd, Rn, imm12, sh, S, op, sf)
}
and __DecodeA64_DataProcImm ((pc, ([_, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 19)) = {
    SEE = 19;
    let Rd = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 0, 5);
    let Rn = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 5, 5);
    let imm12 = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 10, 12);
    let sh = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 22, 1);
    let S = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 29, 1);
    let op = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 30, 1);
    let sf = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 31, 1);
    decode_adds_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate(Rd, Rn, imm12, sh, S, op, sf)
}
and __DecodeA64_DataProcImm ((pc, ([_, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 20)) = {
    SEE = 20;
    let Rd = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 0, 5);
    let Rn = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 5, 5);
    let imm12 = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 10, 12);
    let sh = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 22, 1);
    let S = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 29, 1);
    let op = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 30, 1);
    let sf = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 31, 1);
    decode_sub_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate(Rd, Rn, imm12, sh, S, op, sf)
}
and __DecodeA64_DataProcImm ((pc, ([_, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 21)) = {
    SEE = 21;
    let Rd = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 0, 5);
    let Rn = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 5, 5);
    let imm12 = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 10, 12);
    let sh = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 22, 1);
    let S = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 29, 1);
    let op = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 30, 1);
    let sf = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 31, 1);
    decode_subs_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate(Rd, Rn, imm12, sh, S, op, sf)
}
and __DecodeA64_DataProcImm ((pc, ([0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 26)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcImm ((pc, ([0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 34)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcImm ((pc, ([0b1, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 35)) = {
    SEE = 35;
    let Rd = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 0, 5);
    let immhi = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 5, 19);
    let immlo = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 29, 2);
    let op = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 31, 1);
    decode_adrp_aarch64_instrs_integer_arithmetic_address_pc_rel(Rd, immhi, immlo, op)
}
and __DecodeA64_DataProcImm ((pc, ([_, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 40)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcImm ((pc, ([_, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 41)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcImm ((pc, ([_, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 42)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcImm ((pc, ([_, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 43)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcImm ((pc, ([_, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 76)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcImm ((pc, ([_, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 77)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcImm ((pc, ([_, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 78)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcImm ((pc, ([_, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 206)) = {
    SEE = 206;
    let Rd = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 0, 5);
    let Rn = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 5, 5);
    let imms = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 10, 6);
    let Rm = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 16, 5);
    let N = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 22, 1);
    let sf = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 31, 1);
    decode_extr_aarch64_instrs_integer_ins_ext_extract_immediate(Rd, Rn, imms, Rm, N, sf)
}
and __DecodeA64_DataProcImm ((pc, ([_, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 696)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcImm ((pc, ([_, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 697)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcImm ((pc, ([_, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 698)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcImm ((pc, ([_, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 832)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcImm ((pc, ([_, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 847)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcImm ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 990)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcImm ((pc, ([_, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1018)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcImm ((pc, ([_, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1021)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcImm (_, _) = throw(Error_Undefined())

val __DecodeA64_BranchExcSys : (int, bitvector(32)) -> unit

$[complete]
function __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, _, 0b1, 0b1, 0b0, _, 0b1, 0b1, 0b1, 0b1, 0b1] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 63)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, _, 0b1, 0b1, 0b1, _, 0b1, 0b1, 0b1, 0b1, 0b1] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 65)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, (0b11010101000000000100000001011111 as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 66)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b0, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 67)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 68)) = {
    SEE = 68;
    let imm26 = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 0, 26);
    let op = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 31, 1);
    decode_bl_aarch64_instrs_branch_unconditional_immediate(imm26, op)
}
and __DecodeA64_BranchExcSys ((pc, ([0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, 0b0, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 69)) = {
    SEE = 69;
    let cond = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 0, 4);
    let imm19 = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 5, 19);
    decode_b_cond_aarch64_instrs_branch_conditional_cond(cond, imm19)
}
and __DecodeA64_BranchExcSys ((pc, ([0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, 0b1, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 70)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 90)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 91)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 92)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, _, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 93)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 94)) = {
    SEE = 94;
    let Rm = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 0, 5);
    let Rn = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 5, 5);
    let M = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 10, 1);
    let A = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 11, 1);
    let op = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 21, 2);
    let Z = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 24, 1);
    decode_ret_aarch64_instrs_branch_unconditional_register(Rm, Rn, M, A, op, Z)
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, _, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 95)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 96)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 97)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, (0b11010101000000110010010100011111 as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 98)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, (0b11010101000000110010001011011111 as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 99)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, (0b11010101000000110010001010011111 as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 100)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, (0b11010101000000110010000011011111 as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 101)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, (0b11010101000000110010001000011111 as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 102)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, (0b11010101000000110010001001111111 as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 103)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, 0b1] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 104)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, (0b11010101000000110010000000011111 as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 105)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, (0b11010101000000110010001000111111 as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 106)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, (0b11010101000000110010000010011111 as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 107)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, (0b11010101000000110010000010111111 as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 108)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, (0b11010101000000110010001001011111 as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 109)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, (0b11010101000000110010000001011111 as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 110)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, (0b11010101000000110010000001111111 as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 111)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, (0b11010101000000110010000000111111 as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 112)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([_, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 117)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([_, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 118)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, (0b11010101000000000100000000011111 as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 123)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, _, _, _, _, 0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 124)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b1] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 192)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b0] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 193)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b1] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 194)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, _, _, _, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 195)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, (0b11010110101111110000001111100000 as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 196)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, _, _, _, _, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 197)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, _, _, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 198)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, (0b11010110100111110000001111100000 as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 203)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, _, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 204)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 478)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b0] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 479)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, _, _, _, _, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 483)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 699)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 700)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 701)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 702)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, 0b1] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 703)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, _, 0b1, 0b0, 0b0, _, 0b1, 0b1, 0b1, 0b1, 0b1] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 712)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, _, 0b1, 0b0, 0b1, _, 0b1, 0b1, 0b1, 0b1, 0b1] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 714)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, (0b11010101000000110011000011111111 as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 768)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b1] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 846)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b1] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 999)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1004)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1005)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1006)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([_, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1009)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([_, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1010)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1011)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, (0b11010101000000110011000001111111 as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1012)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1015)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1016)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1028)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, ([0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1029)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, (0b11010101000000000100000000111111 as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1030)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys ((pc, (0b11010101000000110010000011111111 as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1033)) = {
    throw(Error_Undefined())
}
and __DecodeA64_BranchExcSys (_, _) = throw(Error_Undefined())

val __DecodeA64_LoadStore : (int, bitvector(32)) -> unit

$[complete]
function __DecodeA64_LoadStore ((pc, ([0b1, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, _, 0b1, _, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 113)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, _, 0b1, _, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 114)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, _, 0b1, _, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 115)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, _, 0b1, _, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 116)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 153)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 154)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 155)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 156)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 157)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 158)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 159)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 160)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 161)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 162)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 163)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 164)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 165)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 166)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 167)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 168)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 169)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 170)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 171)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 172)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 173)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 174)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 175)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 176)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 177)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 178)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 179)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 180)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 181)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 182)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 183)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b0, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 184)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 475)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 476)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 484)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 485)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 486)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 487)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 488)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 489)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 490)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 491)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 492)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 493)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 494)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 495)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 496)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 497)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 498)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 499)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 500)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 501)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 502)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 503)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 504)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 505)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 506)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 507)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 508)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 509)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 510)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 511)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 512)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 513)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 514)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 515)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 516)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 517)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 518)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 519)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 520)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 521)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 522)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 523)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 524)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 525)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 526)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 527)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 528)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 529)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 530)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 531)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 532)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 533)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 534)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 535)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 536)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 537)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 538)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 539)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 540)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 541)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 542)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 543)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 544)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 545)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 546)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 547)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 548)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 549)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 550)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 551)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 552)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 553)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 554)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 555)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 556)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 557)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 558)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 559)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 560)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 561)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 562)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 563)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 564)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 565)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 566)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 567)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 568)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 569)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 570)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 571)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 572)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 573)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 574)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 575)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 576)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 577)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 578)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 579)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 580)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 581)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 582)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 583)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 584)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 585)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 586)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 587)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 588)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 589)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 590)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 591)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 592)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 593)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 594)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 595)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 596)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 597)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 598)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 599)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 600)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 601)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 602)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 603)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 604)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 605)) = {
    SEE = 605;
    let Rt = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 0, 5);
    let Rn = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 5, 5);
    let Rt2 = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 10, 5);
    let imm7 = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 15, 7);
    let L = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 22, 1);
    let opc = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 30, 2);
    decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset(Rt, Rn, Rt2, imm7, L, opc)
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 606)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 607)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 608)) = {
    SEE = 608;
    let Rt = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 0, 5);
    let Rn = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 5, 5);
    let Rt2 = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 10, 5);
    let imm7 = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 15, 7);
    let L = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 22, 1);
    let opc = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 30, 2);
    decode_stp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset(Rt, Rn, Rt2, imm7, L, opc)
}
and __DecodeA64_LoadStore ((pc, ([_, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 609)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 610)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 611)) = {
    SEE = 611;
    let Rt = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 0, 5);
    let Rn = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 5, 5);
    let Rt2 = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 10, 5);
    let imm7 = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 15, 7);
    let L = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 22, 1);
    let opc = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 30, 2);
    decode_ldp_gen_aarch64_instrs_memory_pair_general_offset(Rt, Rn, Rt2, imm7, L, opc)
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 612)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 613)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 614)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 615)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 616)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 617)) = {
    SEE = 617;
    let Rt = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 0, 5);
    let Rn = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 5, 5);
    let Rt2 = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 10, 5);
    let imm7 = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 15, 7);
    let L = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 22, 1);
    let opc = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 30, 2);
    decode_stp_gen_aarch64_instrs_memory_pair_general_offset(Rt, Rn, Rt2, imm7, L, opc)
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 618)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 619)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 620)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 621)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 622)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 623)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 624)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 625)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 626)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 627)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 628)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 629)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 630)) = {
    SEE = 630;
    let Rt = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 0, 5);
    let Rn = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 5, 5);
    let imm12 = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 10, 12);
    let opc = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 22, 2);
    let size = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 30, 2);
    decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned(Rt, Rn, imm12, opc, size)
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 631)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 632)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 633)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 634)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 635)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 636)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 637)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 638)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 639)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 640)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 641)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 642)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 643)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 644)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 645)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 646)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 647)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 648)) = {
    SEE = 648;
    let Rt = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 0, 5);
    let Rn = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 5, 5);
    let imm12 = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 10, 12);
    let opc = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 22, 2);
    let size = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 30, 2);
    decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned(Rt, Rn, imm12, opc, size)
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 649)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 650)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 651)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 652)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 653)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 654)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 655)) = {
    SEE = 655;
    let Rt = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 0, 5);
    let Rn = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 5, 5);
    let S = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 12, 1);
    let option_name = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 13, 3);
    let Rm = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 16, 5);
    let opc = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 22, 2);
    let size = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 30, 2);
    decode_ldr_reg_gen_aarch64_instrs_memory_single_general_register(Rt, Rn, S, option_name, Rm, opc, size)
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 656)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 657)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, _, 0b1, _, _, _, _, _, _, _, _, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 658)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, _, 0b1, _, _, _, _, _, _, _, _, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 659)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 660)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, 0b1, _, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "&", "is_infix" = true }] and_bool(not_bool(($[complete] (match $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 0, 5) {
  [0b1, 0b1, _, _, _] => true,
  _ => false
})) : bool), $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 661))) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 662)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 663)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 664)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b1, _, _, _, _, _, _, _, _, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 665)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b0, 0b1, _, _, _, _, _, _, _, _, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 666)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, _, _, _, _, _, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 667)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 668)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 669)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 670)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 671)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 672)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 673)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 674)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 675)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 676)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 677)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 678)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 679)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 680)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 681)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 682)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 683)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 684)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 685)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 686)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 687)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 688)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 689)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 716)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 720)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 721)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 722)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 723)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 724)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 725)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 726)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 727)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 728)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 729)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 730)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 731)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 732)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 733)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 734)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 735)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, 0b1, _, _, 0b1, 0b0, _, _, _, _, _, 0b1, 0b1, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 743)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 787)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 788)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 789)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 790)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 792)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 793)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 794)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([_, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 795)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 969)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 970)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 971)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 972)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 973)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 974)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 975)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 976)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 977)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 978)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 979)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 980)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 981)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 982)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 983)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 984)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 985)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 986)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 987)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 988)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 989)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b1, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1000)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1001)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1002)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1003)) = {
    throw(Error_Undefined())
}
and __DecodeA64_LoadStore (_, _) = throw(Error_Undefined())

val __DecodeA64_DataProcReg : (int, bitvector(32)) -> unit

$[complete]
function __DecodeA64_DataProcReg ((pc, ([_, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 6)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 7)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 8)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 9)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, _, _, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 14)) = {
    SEE = 14;
    let Rd = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 0, 5);
    let Rn = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 5, 5);
    let imm6 = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 10, 6);
    let Rm = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 16, 5);
    let shift = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 22, 2);
    let S = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 29, 1);
    let op = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 30, 1);
    let sf = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 31, 1);
    decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg(Rd, Rn, imm6, Rm, shift, S, op, sf)
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, _, _, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 15)) = {
    SEE = 15;
    let Rd = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 0, 5);
    let Rn = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 5, 5);
    let imm6 = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 10, 6);
    let Rm = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 16, 5);
    let shift = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 22, 2);
    let S = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 29, 1);
    let op = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 30, 1);
    let sf = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 31, 1);
    decode_adds_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg(Rd, Rn, imm6, Rm, shift, S, op, sf)
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, _, _, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 16)) = {
    SEE = 16;
    let Rd = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 0, 5);
    let Rn = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 5, 5);
    let imm6 = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 10, 6);
    let Rm = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 16, 5);
    let shift = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 22, 2);
    let S = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 29, 1);
    let op = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 30, 1);
    let sf = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 31, 1);
    decode_sub_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg(Rd, Rn, imm6, Rm, shift, S, op, sf)
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, _, _, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 17)) = {
    SEE = 17;
    let Rd = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 0, 5);
    let Rn = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 5, 5);
    let imm6 = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 10, 6);
    let Rm = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 16, 5);
    let shift = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 22, 2);
    let S = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 29, 1);
    let op = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 30, 1);
    let sf = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 31, 1);
    decode_subs_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg(Rd, Rn, imm6, Rm, shift, S, op, sf)
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 22)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 23)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 24)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 25)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 48)) = {
    SEE = 48;
    let Rd = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 0, 5);
    let Rn = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 5, 5);
    let imm6 = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 10, 6);
    let Rm = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 16, 5);
    let N = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 21, 1);
    let shift = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 22, 2);
    let opc = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 29, 2);
    let sf = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 31, 1);
    decode_and_log_shift_aarch64_instrs_integer_logical_shiftedreg(Rd, Rn, imm6, Rm, N, shift, opc, sf)
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 49)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 50)) = {
    SEE = 50;
    let Rd = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 0, 5);
    let Rn = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 5, 5);
    let imm6 = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 10, 6);
    let Rm = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 16, 5);
    let N = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 21, 1);
    let shift = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 22, 2);
    let opc = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 29, 2);
    let sf = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 31, 1);
    decode_bic_log_shift_aarch64_instrs_integer_logical_shiftedreg(Rd, Rn, imm6, Rm, N, shift, opc, sf)
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 51)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 52)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 53)) = {
    SEE = 53;
    let Rd = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 0, 5);
    let Rn = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 5, 5);
    let imm6 = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 10, 6);
    let Rm = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 16, 5);
    let N = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 21, 1);
    let shift = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 22, 2);
    let opc = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 29, 2);
    let sf = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 31, 1);
    decode_eor_log_shift_aarch64_instrs_integer_logical_shiftedreg(Rd, Rn, imm6, Rm, N, shift, opc, sf)
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 54)) = {
    SEE = 54;
    let Rd = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 0, 5);
    let Rn = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 5, 5);
    let imm6 = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 10, 6);
    let Rm = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 16, 5);
    let N = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 21, 1);
    let shift = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 22, 2);
    let opc = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 29, 2);
    let sf = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 31, 1);
    decode_orn_log_shift_aarch64_instrs_integer_logical_shiftedreg(Rd, Rn, imm6, Rm, N, shift, opc, sf)
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 55)) = {
    SEE = 55;
    let Rd = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 0, 5);
    let Rn = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 5, 5);
    let imm6 = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 10, 6);
    let Rm = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 16, 5);
    let N = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 21, 1);
    let shift = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 22, 2);
    let opc = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 29, 2);
    let sf = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 31, 1);
    decode_orr_log_shift_aarch64_instrs_integer_logical_shiftedreg(Rd, Rn, imm6, Rm, N, shift, opc, sf)
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 56)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 57)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 58)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 59)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, _, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 60)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, _, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 61)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 62)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 64)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b0, _, _, _, _, _, 0b0, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 119)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b0, _, _, _, _, _, 0b0, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 120)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, 0b1, 0b0, _, _, _, _, _, 0b0, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 121)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, 0b1, 0b0, _, _, _, _, _, 0b0, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 122)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 127)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 128)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 151)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 185)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 186)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 187)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 188)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 189)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 190)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 191)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 477)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 482)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 690)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 691)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, _, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 708)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, _, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 709)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 710)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, _, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 711)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, _, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 713)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 719)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 736)) = {
    SEE = 736;
    let Rd = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 0, 5);
    let Rn = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 5, 5);
    let opc = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 10, 2);
    let sf = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 31, 1);
    decode_rev_aarch64_instrs_integer_arithmetic_rev(Rd, Rn, opc, sf)
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 737)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 738)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, 0b0, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 742)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 781)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 782)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, 0b0, 0b1, 0b1, 0b0, 0b1] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 791)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 828)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 829)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 830)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 831)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 833)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 848)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 861)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 862)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 991)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 992)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1019)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1020)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg ((pc, ([0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, _, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1032)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcReg (_, _) = throw(Error_Undefined())

val __DecodeA64_DataProcFPSIMD : (int, bitvector(32)) -> unit

$[complete]
function __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 2)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 3)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 4)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 5)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 10)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 11)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 12)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 13)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 27)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 28)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 29)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 30)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 31)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 32)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 33)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 36)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 37)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 38)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 39)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 44)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 45)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 46)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 47)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 71)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 72)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 73)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 74)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 75)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 79)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 80)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 81)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 82)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, _, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 83)) = {
    SEE = 83;
    let Rd = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 0, 5);
    let h = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 5, 1);
    let g = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 6, 1);
    let f = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 7, 1);
    let e = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 8, 1);
    let d = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 9, 1);
    let cmode = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 12, 4);
    let c = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 16, 1);
    let b = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 17, 1);
    let a = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 18, 1);
    let op = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 29, 1);
    let Q = $[overloaded { "name" = "Slice", "is_infix" = false }] slice(__opcode, 30, 1);
    decode_movi_advsimd_aarch64_instrs_vector_logical(Rd, h, g, f, e, d, cmode, c, b, a, op, Q)
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 84)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 85)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 86)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 87)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 88)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 89)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 125)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 126)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 129)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 130)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 131)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 132)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 133)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 134)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 135)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 136)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 137)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 138)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 139)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 140)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 141)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 142)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 143)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 144)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 145)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 146)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 147)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 148)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 149)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 150)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 152)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 199)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 200)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 201)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 202)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, _, _, _, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 205)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 207)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 208)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 209)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 210)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 211)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 212)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 213)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 214)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 215)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 216)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 217)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 218)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 219)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 220)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 221)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 222)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 223)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 224)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 225)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 226)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 227)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 228)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 229)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 230)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 231)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 232)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 233)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 234)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 235)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 236)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 237)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 238)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 239)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 240)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 241)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 242)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 243)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 244)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 245)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 246)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b0, _, _, _, _, _, 0b1, 0b1, 0b1, _, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 247)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, _, _, _, _, 0b0, 0b1, _, _, _, _, _, 0b0, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 248)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, _, _, _, _, 0b0, 0b1, _, _, _, _, _, 0b1, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 249)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 250)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 251)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 252)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 253)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 254)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 255)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 256)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 257)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 258)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 259)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 260)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 261)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 262)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 263)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 264)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 265)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b0, _, _, _, _, _, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 266)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, 0b0, _, _, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 267)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 268)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 269)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 270)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 271)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, _, 0b0, 0b0, 0b0] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 272)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, 0b1, _, 0b0, 0b0, 0b0] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 273)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, _, _, _, _, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 274)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b1, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 275)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 276)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 277)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 278)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 279)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 280)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 281)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 282)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 283)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 284)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 285)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 286)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 287)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 288)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 289)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 290)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 291)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 292)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 293)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 294)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, _, 0b1, 0b1, _, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 295)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 296)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 297)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 298)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 299)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 300)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 301)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 302)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 303)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 304)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 305)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 306)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 307)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 308)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 309)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 310)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 311)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 312)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 313)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 314)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 315)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 316)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 317)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 318)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 319)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 320)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 321)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 322)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 323)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 324)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 325)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 326)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 327)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 328)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 329)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 330)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 331)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 332)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 333)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 334)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 335)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 336)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([_, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 337)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 338)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 339)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 340)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 341)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 342)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 343)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 344)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, 0b0, _, _, _, _, _, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 345)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, 0b0, _, _, _, _, _, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 346)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, 0b1, _, _, _, _, _, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 347)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, 0b1, _, _, _, _, _, 0b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 348)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 349)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 350)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 351)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 352)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 353)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 354)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 355)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 356)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 357)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 358)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 359)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 360)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 361)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 362)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 363)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 364)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 365)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 366)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 367)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 368)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 369)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 370)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 371)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 372)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 373)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 374)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 375)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 376)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 377)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 378)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 379)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 380)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 381)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 382)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 383)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 384)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 385)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 386)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 387)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 388)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 389)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 390)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 391)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 392)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 393)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 394)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 395)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 396)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 397)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 398)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, 0b0, 0b1, 0b0, 0b0, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 399)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, 0b1, 0b1, 0b0, 0b0, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 400)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 401)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 402)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 403)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 404)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 405)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, _, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 406)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 407)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 408)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 409)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 410)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 411)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 412)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 413)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 414)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 415)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 416)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 417)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 418)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 419)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 420)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 421)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 422)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 423)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 424)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 425)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 426)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 427)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 428)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 429)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 430)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 431)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 432)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 433)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 434)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 435)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 436)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 437)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 438)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 439)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 440)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 441)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 442)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 443)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 444)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 445)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 446)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 447)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 448)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 449)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 450)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 451)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 452)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 453)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 454)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 455)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 456)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 457)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 458)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 459)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 460)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 461)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 462)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 463)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 464)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 465)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 466)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 467)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 468)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 469)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 470)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 471)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 472)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 473)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 474)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, _, _, _, _, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 480)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 481)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 692)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 693)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 694)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, 0b0, 0b1, 0b0, 0b0, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 695)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 704)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 705)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 706)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 707)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 715)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 717)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 718)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 739)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 740)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 741)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 744)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 745)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 746)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 747)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 748)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 749)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 750)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 751)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 752)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 753)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 754)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 755)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 756)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 757)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 758)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 759)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 760)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 761)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 762)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 763)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 764)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 765)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 766)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 767)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 769)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 770)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 771)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 772)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 773)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 774)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 775)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 776)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 777)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 778)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 779)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 780)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b0, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 783)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b0, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 784)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, 0b1, 0b1, 0b1, 0b0, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 785)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, 0b1, 0b1, 0b1, 0b0, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 786)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 796)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 797)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 798)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 799)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 800)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 801)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 802)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 803)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 804)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 805)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 806)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 807)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 808)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 809)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 810)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 811)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 812)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 813)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 814)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 815)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 816)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 817)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 818)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 819)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 820)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 821)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, 0b1, 0b0, _, _, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 822)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, 0b1, 0b0, _, _, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 823)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, 0b1, 0b0, _, _, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 824)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, 0b1, 0b0, _, _, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 825)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 826)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 827)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 834)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 835)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 836)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b1, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 837)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 838)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 839)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 840)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 841)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 842)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 843)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 844)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 845)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 849)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 850)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 851)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b1, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 852)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 853)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, 0b0, 0b1, 0b1, 0b0, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 854)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 855)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, 0b0, 0b1, 0b1, 0b0, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 856)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 857)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 858)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, 0b1, 0b0, 0b1, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 859)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 860)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 863)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 864)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, 0b1, 0b0, 0b1, 0b0, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 865)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, 0b1, 0b0, 0b1, 0b0, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 866)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 867)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 868)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 869)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 870)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 871)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 872)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 873)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 874)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 875)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 876)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, 0b0, 0b1, 0b1, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 877)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, 0b0, 0b1, 0b1, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 878)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 879)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 880)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 881)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 882)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 883)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 884)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 885)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b0, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 886)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, 0b1, 0b1, 0b0, 0b0, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 887)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, 0b1, 0b1, 0b0, 0b0, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 888)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, 0b1, 0b1, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 889)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, 0b1, 0b1, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 890)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 891)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 892)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, 0b1, 0b0, 0b1, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 893)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, 0b1, 0b0, 0b1, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 894)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b0, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 895)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b0, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 896)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b0, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 897)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b0, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 898)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, 0b1, 0b1, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 899)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, 0b1, 0b1, 0b0, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 900)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 901)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 902)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 903)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 904)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 905)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 906)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 907)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 908)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 909)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 910)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 911)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 912)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 913)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 914)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 915)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 916)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 917)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 918)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 919)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 920)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 921)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 922)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 923)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 924)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 925)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 926)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 927)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 928)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 929)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 930)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 931)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 932)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 933)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b1, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 934)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 935)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 936)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 937)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 938)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 939)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 940)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 941)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 942)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 943)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 944)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 945)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 946)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 947)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 948)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 949)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b1, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 950)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 951)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 952)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 953)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 954)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 955)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 956)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 957)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 958)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 959)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 960)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 961)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 962)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 963)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 964)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 965)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 966)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 967)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, 0b1, 0b0, 0b1, 0b0, 0b0, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 968)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, 0b0, _, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 993)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, 0b1, 0b1, 0b1, 0b1, _, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 994)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 995)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 996)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, 0b1, 0b1, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 997)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 998)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, _, _, 0b0, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1007)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, _, _, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1008)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1013)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b0, _, _, _, _, _, 0b0, 0b1, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1014)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b0, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1022)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1023)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b1, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1024)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1025)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b0, _, _, _, _, _, 0b0, 0b0, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1026)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b0, _, _, _, _, _, 0b0, 0b1, 0b0, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1027)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b1, 0b1, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, 0b1, 0b0, 0b0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1031)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b1, 0b0, 0b0, 0b0, 0b0, 0b1, 0b0, 0b0, 0b1, 0b0, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1034)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b0, _, _, _, _, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1035)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD ((pc, ([0b0, _, 0b0, 0b0, 0b1, 0b1, 0b1, 0b0, _, _, 0b0, _, _, _, _, _, 0b0, 0b1, 0b1, 0b1, 0b1, 0b0, _, _, _, _, _, _, _, _, _, _] as __opcode)) if $[overloaded { "name" = "<", "is_infix" = true }] lt_int(SEE, 1036)) = {
    throw(Error_Undefined())
}
and __DecodeA64_DataProcFPSIMD (_, _) = throw(Error_Undefined())

val __DecodeA64 : (int, bitvector(32)) -> unit

$[complete]
function __DecodeA64 (pc, opcode) = $[complete] match opcode {
  ([0b0, _, _] @ 0x0 @ _) => __DecodeA64_Reserved(pc, opcode),
  ([0b1, _, _] @ 0x0 @ _) => __DecodeA64_SME(pc, opcode),
  ([_, _, _] @ 0x1 @ _) => __DecodeA64_Unallocated1(pc, opcode),
  ([_, _, _] @ 0x2 @ _) => __DecodeA64_SVE(pc, opcode),
  ([_, _, _] @ 0x3 @ _) => __DecodeA64_Unallocated2(pc, opcode),
  ([_, _, _] @ 0b100 @ _) => __DecodeA64_DataProcImm(pc, opcode),
  ([_, _, _] @ 0b101 @ _) => __DecodeA64_BranchExcSys(pc, opcode),
  ([_, _, _, _, 0b1, _, 0b0] @ _) => __DecodeA64_LoadStore(pc, opcode),
  ([_, _, _, _] @ 0b101 @ _) => __DecodeA64_DataProcReg(pc, opcode),
  ([_, _, _, _] @ _ : bitvector(3) @ _) => __DecodeA64_DataProcFPSIMD(pc, opcode)
}

val bridge_step : bitvector(32) -> unit

$[complete]
function bridge_step opcode = {
    SEE = $[overloaded { "name" = "negate", "is_infix" = false }] negate_atom(1);
    __BranchTaken = false;
    __DecodeA64($[overloaded { "name" = "UInt", "is_infix" = false }] UInt0(_PC), opcode);
    if not_bool(__BranchTaken) then {
        _PC = $[overloaded { "name" = "vector_subrange", "is_infix" = false }] $[notation { "level" = 0, "syntax" = [10, "[", 0, " .. ", 0, "]"] }] subrange_bits($[overloaded { "name" = "+", "is_infix" = true }] add_bits_int(_PC, 4), 63, 0)
    };
    ()
}
