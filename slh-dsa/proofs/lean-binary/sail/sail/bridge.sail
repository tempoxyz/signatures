/* Bridge entry point: the decode+execute core of one A64 instruction, as in
   sail-arm's step_model/__InstructionExecute (src/fetch.sail, src/elfmain.sail)
   without fetch, interrupts, PMU/SPE/debug/BTYPE bookkeeping:
     SEE = -1; __BranchTaken = false; __DecodeA64(UInt(_PC), opcode);
     if not(__BranchTaken) then _PC = _PC + 4                                  */

val bridge_step : bits(32) -> unit

function bridge_step(opcode) = {
    SEE = -1;
    __BranchTaken = false;
    __DecodeA64(UInt(_PC), opcode);
    if not_bool(__BranchTaken) then {
        _PC = (_PC + 4)[63 .. 0]
    }
}
