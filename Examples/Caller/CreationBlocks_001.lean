import Reasoning.Reach
import Reasoning.BlockDefs
import Reasoning.Initcode
import Examples.Caller.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace callerCreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left callerCreationBytecode

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem callerCreation_block_0 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (callerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RDret fork (callerCreationBytecode ++ tail) g s0 σ (((callerCreationBytecode ++ tail).write (UInt256.ofNat 12).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 567).toNat).readWithPadding (⟨0⟩ : UInt256).toNat (UInt256.ofNat 567).toNat) := by
  let r0 := h
  have d0 := Examples.Caller.CreationBytecode.decodes_code tail (t := 0) rfl
  have r1 := r0.push2 (UInt256.ofNat 567) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push1 (UInt256.ofNat 12) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genCodecopy r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 567) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.push0 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  exact RD.genRet r6 d6.head (by evm_ov)

end callerCreationBlocks
