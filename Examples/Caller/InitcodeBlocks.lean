import Reasoning.Reach
import Reasoning.Memory
import Reasoning.JumpDest
import Examples.Caller.Initcode

namespace Examples.Caller.InitcodeBlocks

open EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

set_option maxRecDepth 10000

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem callerInit_block_0 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {out : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hret : Holds (memoryWrite (grow mem [((0 : U256), (567 : U256))]) 0 ⟨(bufferRead callerInitcode 12 567).toArray⟩) 0 out)
    (hretsize : out.size = 567)
    (h : RD fork callerInitcode msg g e0 0 R mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have r1 := r0.push2 (567 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r2 := r1.push1 (12 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r3 := r2.push0 (op_at hF) (by rd_ov)
  have r4 := RD.genCodecopy r3 (op_at hF)
  have r5 := r4.push2 (567 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r6 := r5.push0 (op_at hF) (by rd_ov)
  exact r6.retHolds (op_at hF) hret hretsize

end Examples.Caller.InitcodeBlocks
