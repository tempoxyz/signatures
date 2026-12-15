import HarnessX86.HashProof
import HarnessX86.HashTake
import HarnessX86.HashOutputs
import HarnessX86.HashTail
import HarnessX86.Hash16Blocks
import HarnessX86.Hash24Blocks
import HarnessX86.Hash32Blocks
import HarnessX86.Tree16Blocks
import HarnessX86.Tree24Blocks
import HarnessX86.Tree32Blocks

namespace HarnessX86.Process

theorem hash16_code : Hash.Code hash16 :=
  ⟨by decide, start16_correct, hash16_enter, hash16_input, hash16_clone,
    hash16_zero, hash16_pad, hash16_out, hash16_ret⟩

theorem hash24_code : Hash.Code hash24 :=
  ⟨by decide, start24_correct, hash24_enter, hash24_input, hash24_clone,
    hash24_zero, hash24_pad, hash24_out, hash24_ret⟩

theorem hash32_code : Hash.Code hash32 :=
  ⟨by decide, start32_correct, hash32_enter, hash32_input, hash32_clone,
    hash32_zero, hash32_pad, hash32_out, hash32_ret⟩

theorem tree16_code : Hash.Code tree16 :=
  ⟨by decide, start16_correct, tree16_enter, tree16_input, tree16_clone,
    tree16_zero, tree16_pad, tree16_out, tree16_ret⟩

theorem tree24_code : Hash.Code tree24 :=
  ⟨by decide, start24_correct, tree24_enter, tree24_input, tree24_clone,
    tree24_zero, tree24_pad, tree24_out, tree24_ret⟩

theorem tree32_code : Hash.Code tree32 :=
  ⟨by decide, start32_correct, tree32_enter, tree32_input, tree32_clone,
    tree32_zero, tree32_pad, tree32_out, tree32_ret⟩

end HarnessX86.Process
