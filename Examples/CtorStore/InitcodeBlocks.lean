import Reasoning.Reach
import Reasoning.Memory
import Reasoning.JumpDest
import Examples.CtorStore.CreationBytecode

namespace Examples.CtorStore.InitcodeBlocks

open EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

set_option maxRecDepth 10000

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem ctorStoreInit_block_0 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m7 : U256} {out : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hm7 : Holds (memoryWrite (grow mem [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (ctorStoreCreationBytecode ++ tail) 28 32).toArray⟩) 0 (wordBytes m7))
    (hstatic : msg.isStatic = false)
    (hret : Holds (memoryWrite (grow (memoryWrite (grow mem [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (ctorStoreCreationBytecode ++ tail) 28 32).toArray⟩) [((0 : U256), (8 : U256))]) 0 ⟨(bufferRead (ctorStoreCreationBytecode ++ tail) 20 8).toArray⟩) 0 out)
    (hretsize : out.size = 8)
    (h : RD fork (ctorStoreCreationBytecode ++ tail) msg g e0 0 R mem rdata st C)
    : RDret fork msg e0 (sstoreState st msg.currentTarget (U256.toBeBytes (0 : U256)) m7) out := by
  have r0 := h
  have d0 := Examples.CtorStore.CreationBytecode.decodes_code tail hF (t := 0) rfl
  have r1 := r0.push1 (32 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push1 (28 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genCodecopy r3 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.mloadHolds d5.head hm7
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  obtain ⟨C1, hC1, r8⟩ := r7.sstore d7.head hstatic
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (8 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.push1 (20 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.push0 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := RD.genCodecopy r11 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (8 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push0 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  exact r14.retHolds d14.head hret hretsize

/-- Automatically generated RD summary for bytecode block at pc 20. -/
theorem ctorStoreInit_block_20 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (ctorStoreCreationBytecode ++ tail) msg g e0 20 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.CtorStore.CreationBytecode.decodes_code tail hF (t := 0) rfl).drop 15 20 rfl
  have r1 := r0.push1 (128 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mstoreW d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  exact RD.genRev r5 d5.head

end Examples.CtorStore.InitcodeBlocks
