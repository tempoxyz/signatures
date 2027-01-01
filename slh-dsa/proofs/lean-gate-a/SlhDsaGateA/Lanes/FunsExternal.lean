module
public import Aeneas
@[expose] public section

/-- Name the pinned Aeneas checked conversion at the monomorphic path
used by the generated blanket `TryInto` implementation. -/
abbrev slh_dsa_lanes.U32.Insts.CoreConvertTryFromUsize.try_from :=
  Aeneas.Std.core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from
