module
public import Kxdispatch.Types
public import Kavxperm.Funs
public import Kavx2perm.Funs
public import Gather512.FunsExternal
@[expose] public section
namespace KxdispatchRust
abbrev shake256.parallel.avx512.permute := KavxpermRust.shake256.parallel.avx512.permute
abbrev shake256.parallel.avx2.permute := Kavx2permRust.shake256.parallel.avx2.permute
abbrev sha256.x86.avx512_available := GatherRust.sha256.x86.avx512_available
/-- Runtime AVX2 detection is a fixed CPU/OS input. Both results are covered. -/
opaque avx2Available : Bool
def sha256.x86.avx2_available : Aeneas.Std.Result Bool := .ok avx2Available
end KxdispatchRust
