
import Sail.Sail
import THE_MODULE_NAME.Defs
import THE_MODULE_NAME.SpecializationV1

open Sail
open THE_MODULE_NAME

abbrev sign_extend {w : Nat} (x : BitVec w) (w' : Nat) := Sail.BitVec.signExtend x w'

def dec_str (x : Int) := x.repr
def hex_str (x : Int) := x.toHex

def putchar (_ : Int) : Unit := ()

def sleep_request (_ : Unit) : SailM Unit := pure ()
def wakeup_request (_ : Unit) : SailM Unit := pure ()

macro_rules | `(tactic| decreasing_trivial) => `(tactic| unfold Int.ediv <;> decreasing_trivial)
/-
macro_rules | `(tactic| decreasing_trivial) => `(tactic|
  first
  | grind
  | decide
  | sorry)
  -/

/-! Bridge: the sliced model was dumped from Sail's interactive mode, which defines the
concurrency-interface memory functions on top of the emulator primitives below.  We implement
them with lean-sail's sequential byte memory (the same \`readBytes\`/\`writeBytes\` that
\`PreSail.sail_mem_read\`/\`sail_mem_write\` use).  Allocation tags are not modelled: any tag
access fails closed. -/
namespace THE_MODULE_NAME
open Sail.ConcurrencyInterfaceV1

def emulator_read_mem (addrsize : Nat) (addr : BitVec addrsize) (n : Nat) : SailM (BitVec (8 * n)) := do
  let (v, _) ← PreSail.readBytes n addr.toNat
  pure v
def emulator_read_mem_ifetch (addrsize : Nat) (addr : BitVec addrsize) (n : Nat) : SailM (BitVec (8 * n)) :=
  emulator_read_mem addrsize addr n
def emulator_read_mem_exclusive (addrsize : Nat) (addr : BitVec addrsize) (n : Nat) : SailM (BitVec (8 * n)) :=
  emulator_read_mem addrsize addr n
def emulator_write_mem (addrsize : Nat) (addr : BitVec addrsize) (n : Nat) (value : BitVec (8 * n)) : SailM Bool := do
  let _ ← PreSail.writeBytes addr.toNat value
  pure true
def emulator_write_mem_exclusive (addrsize : Nat) (addr : BitVec addrsize) (n : Nat) (value : BitVec (8 * n)) : SailM Bool :=
  emulator_write_mem addrsize addr n value
def emulator_read_tag (addrsize : Nat) (_addr : BitVec addrsize) : SailM Bool :=
  throw (Sail.Error.Assertion "bridge: allocation tags not modelled")
def emulator_write_tag (addrsize : Nat) (_addr : BitVec addrsize) (_t : Bool) : SailM Unit :=
  throw (Sail.Error.Assertion "bridge: allocation tags not modelled")

end THE_MODULE_NAME

