/-
`bv_lanes`: closes a bit-vector identity bit by bit (the bit index is split case by case and both
sides simplified to the same input bit), using only the kernel (no native reduction).
-/

/-- Prove `x = y` of bit-vectors whose bits are each some fixed input bit. -/
macro "bv_lanes" : tactic => `(tactic| (
  (try simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth])
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  (try simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_ofNat, BitVec.getLsbD_zero])
  repeat (first | omega | (rcases i with _ | i; · simp (config := { decide := true }) [BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, Nat.testBit]))))
