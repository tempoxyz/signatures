import Sail
import ArmSailSimd.Defs
import ArmSailSimd.SpecializationV1
import ArmSailSimd.FakeReal
import ArmSailSimd.ArmExtras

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

/-- Type quantifiers: x : Int -/
def __id (x : Int) : Int :=
  x

