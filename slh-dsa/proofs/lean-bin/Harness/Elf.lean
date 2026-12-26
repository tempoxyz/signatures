/-
The pinned harness executable (`elf-harness/`, rebuilt by `build-harness.sh`), checked against its
SHA-256 when this file is elaborated.
-/
import Arm64
import Arm64.Trusted.Surface.FileBytes

namespace Harness

set_option maxRecDepth 2000000 in
noncomputable def elfBytes : List (BitVec 8) :=
  file_bytes% "../bin/slhdsa-harness.elf" sha256 "ae89adf4a668b24dfdbc74ddb658ee3bd082a760f032a172e7fce7e8c09dc2f1"

end Harness
