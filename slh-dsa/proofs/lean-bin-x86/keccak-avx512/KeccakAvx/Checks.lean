/-
The kernel-checked facts about the abstract runs (decide +kernel on the real code and .rodata
bytes, decoded by Janus' own decoder). The body check takes a few minutes.
-/
import KeccakAvx.Segments

namespace KeccakAvx

set_option maxRecDepth 100000

theorem checkP_ok : okOpt resP checkP = true := by decide +kernel
theorem checkS_ok : okOpt resS checkS = true := by decide +kernel
theorem checkX_ok : okOpt resX checkX = true := by decide +kernel
theorem checkE_ok : okOpt resE checkE = true := by decide +kernel
theorem checkB_ok : okOpt resB checkB = true := by decide +kernel

end KeccakAvx
