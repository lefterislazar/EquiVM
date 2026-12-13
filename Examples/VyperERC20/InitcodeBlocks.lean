import Reasoning.Reach
import Reasoning.Memory
import Reasoning.JumpDest
import Examples.VyperERC20.CreationBytecode

namespace Examples.VyperERC20.InitcodeBlocks

open EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

set_option maxRecDepth 10000

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem vyperERC20Init_block_0_taken (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : msg.value ≠ 0)
    (h : RD fork (vyperERC20CreationBytecode ++ tail) msg g e0 0 R mem rdata st C)
    : RD fork (vyperERC20CreationBytecode ++ tail) msg g e0 103 R mem rdata st (C + (15)) := by
  have r0 := h
  have d0 := Examples.VyperERC20.CreationBytecode.decodes_code tail hF (t := 0) rfl
  have r1 := r0.callvalue d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (103 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (Examples.VyperERC20.CreationBytecode.jumpdest_code tail (t := 103) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20Init_block_0_taken_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : msg.value ≠ 0)
    (h : RD fork (vyperERC20CreationBytecode ++ tail) msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (vyperERC20CreationBytecode ++ tail) msg g e0 103 R mem rdata st C' := by
  exact RD.pack (vyperERC20Init_block_0_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem vyperERC20Init_block_0_fallthrough (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : msg.value = 0)
    (h : RD fork (vyperERC20CreationBytecode ++ tail) msg g e0 0 R mem rdata st C)
    : RD fork (vyperERC20CreationBytecode ++ tail) msg g e0 5 R mem rdata st (C + (15)) := by
  have r0 := h
  have d0 := Examples.VyperERC20.CreationBytecode.decodes_code tail hF (t := 0) rfl
  have r1 := r0.callvalue d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (103 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20Init_block_0_fallthrough_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : msg.value = 0)
    (h : RD fork (vyperERC20CreationBytecode ++ tail) msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (vyperERC20CreationBytecode ++ tail) msg g e0 5 R mem rdata st C' := by
  exact RD.pack (vyperERC20Init_block_0_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 5. -/
theorem vyperERC20Init_block_5 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m13 : U256} {kb24 : ByteArray} {m34 : U256} {out : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hm13 : Holds (memoryWrite (grow mem [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (vyperERC20CreationBytecode ++ tail) 926 32).toArray⟩) 0 (wordBytes m13))
    (hk24 : Holds (writeWord (writeWord (memoryWrite (grow mem [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (vyperERC20CreationBytecode ++ tail) 926 32).toArray⟩) (32 : U256) msg.caller.toU256) (0 : U256) (0 : U256)) 0 kb24)
    (hks24 : kb24.size = 64)
    (hstatic : msg.isStatic = false)
    (hm34 : Holds (memoryWrite (grow (writeWord (writeWord (memoryWrite (grow mem [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (vyperERC20CreationBytecode ++ tail) 926 32).toArray⟩) (32 : U256) msg.caller.toU256) (0 : U256) (0 : U256)) [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (vyperERC20CreationBytecode ++ tail) 926 32).toArray⟩) 0 (wordBytes m34))
    (hret : Holds (memoryWrite (grow (grow (memoryWrite (grow (memoryWrite (grow (writeWord (writeWord (memoryWrite (grow mem [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (vyperERC20CreationBytecode ++ tail) 926 32).toArray⟩) (32 : U256) msg.caller.toU256) (0 : U256) (0 : U256)) [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (vyperERC20CreationBytecode ++ tail) 926 32).toArray⟩) [((64 : U256), (32 : U256))]) 64 ⟨(bufferRead (vyperERC20CreationBytecode ++ tail) 926 32).toArray⟩) [((64 : U256), (32 : U256))]) [((0 : U256), (819 : U256))]) 0 ⟨(bufferRead (vyperERC20CreationBytecode ++ tail) 107 819).toArray⟩) 0 out)
    (hretsize : out.size = 819)
    (h : RD fork (vyperERC20CreationBytecode ++ tail) msg g e0 5 R mem rdata st C)
    : RDret fork msg e0 (sstoreState (sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb24)) m13) msg.currentTarget (U256.toBeBytes (2 : U256)) m34) out := by
  have r0 := h
  have d0 := (Examples.VyperERC20.CreationBytecode.decodes_code tail hF (t := 0) rfl).drop 3 5 rfl
  have r1 := r0.push1 (32 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push2 (926 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genCodecopy r3 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.mloadHolds d5.head hm13
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.caller d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (32 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.mstoreW d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push0 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (64 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push0 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.keccakHolds d14.head hk24 hks24 rfl
  have d15 := d14.next 1 rfl
  obtain ⟨C1, hC1, r16⟩ := r15.sstore d15.head hstatic
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (32 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.push2 (926 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.push0 d18.head (by rd_ov)
  have d19 := d18.next 1 rfl
  have r20 := RD.genCodecopy r19 d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.push0 d20.head (by rd_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.mloadHolds d21.head hm34
  have d22 := d21.next 1 rfl
  have r23 := r22.push1 (2 : U256) d22.head d22.data (by rd_ov)
  have d23 := d22.next 2 rfl
  obtain ⟨C2, hC2, r24⟩ := r23.sstore d23.head hstatic
  have d24 := d23.next 1 rfl
  have r25 := r24.caller d24.head (by rd_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push0 d25.head (by rd_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.push32 (0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef : U256) d26.head d26.data (by rd_ov)
  have d27 := d26.next 33 rfl
  have r28 := r27.push1 (32 : U256) d27.head d27.data (by rd_ov)
  have d28 := d27.next 2 rfl
  have r29 := r28.push2 (926 : U256) d28.head d28.data (by rd_ov)
  have d29 := d28.next 3 rfl
  have r30 := r29.push1 (64 : U256) d29.head d29.data (by rd_ov)
  have d30 := d29.next 2 rfl
  have r31 := RD.genCodecopy r30 d30.head
  have d31 := d30.next 1 rfl
  have r32 := r31.push1 (32 : U256) d31.head d31.data (by rd_ov)
  have d32 := d31.next 2 rfl
  have r33 := r32.push1 (64 : U256) d32.head d32.data (by rd_ov)
  have d33 := d32.next 2 rfl
  have r34 := r33.log3 d33.head hstatic
  have d34 := d33.next 1 rfl
  have r35 := r34.push2 (819 : U256) d34.head d34.data (by rd_ov)
  have d35 := d34.next 3 rfl
  have r36 := r35.push2 (107 : U256) d35.head d35.data (by rd_ov)
  have d36 := d35.next 3 rfl
  have r37 := r36.push2 (0 : U256) d36.head d36.data (by rd_ov)
  have d37 := d36.next 3 rfl
  have r38 := RD.genCodecopy r37 d37.head
  have d38 := d37.next 1 rfl
  have r39 := r38.push2 (819 : U256) d38.head d38.data (by rd_ov)
  have d39 := d38.next 3 rfl
  have r40 := r39.push2 (0 : U256) d39.head d39.data (by rd_ov)
  have d40 := d39.next 3 rfl
  exact r40.retHolds d40.head hret hretsize

/-- Automatically generated RD summary for bytecode block at pc 103. -/
theorem vyperERC20Init_block_103 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (vyperERC20CreationBytecode ++ tail) msg g e0 103 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.VyperERC20.CreationBytecode.decodes_code tail hF (t := 103) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head

end Examples.VyperERC20.InitcodeBlocks
