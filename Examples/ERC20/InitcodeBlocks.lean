import Reasoning.Reach
import Reasoning.Memory
import Reasoning.JumpDest
import Examples.ERC20.CreationBytecode

namespace Examples.ERC20.InitcodeBlocks

open EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `erc20Init_block_0_taken`. -/
abbrev erc20Init_block_0_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem erc20Init_block_0_taken (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork (erc20CreationBytecode ++ tail) msg g e0 0 R mem rdata st C)
    : RD fork (erc20CreationBytecode ++ tail) msg g e0 9 (erc20Init_block_0_taken_stack (msg := msg) (R := R)) mem rdata st (C + (21)) := by
  have r0 := h
  have d0 := Examples.ERC20.CreationBytecode.decodes_code tail hF (t := 0) rfl
  have r1 := r0.callvalue d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (9 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.ERC20.CreationBytecode.jumpdest_code tail (t := 9) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20Init_block_0_taken_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork (erc20CreationBytecode ++ tail) msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (erc20CreationBytecode ++ tail) msg g e0 9 (erc20Init_block_0_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20Init_block_0_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `erc20Init_block_0_fallthrough`. -/
abbrev erc20Init_block_0_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem erc20Init_block_0_fallthrough (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork (erc20CreationBytecode ++ tail) msg g e0 0 R mem rdata st C)
    : RD fork (erc20CreationBytecode ++ tail) msg g e0 6 (erc20Init_block_0_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (21)) := by
  have r0 := h
  have d0 := Examples.ERC20.CreationBytecode.decodes_code tail hF (t := 0) rfl
  have r1 := r0.callvalue d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (9 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20Init_block_0_fallthrough_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork (erc20CreationBytecode ++ tail) msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (erc20CreationBytecode ++ tail) msg g e0 6 (erc20Init_block_0_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20Init_block_0_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 6. -/
theorem erc20Init_block_6 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (erc20CreationBytecode ++ tail) msg g e0 6 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.ERC20.CreationBytecode.decodes_code tail hF (t := 0) rfl).drop 5 6 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Automatically generated RD summary for bytecode block at pc 9. -/
theorem erc20Init_block_9 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m26 : U256} {kb38 out : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hm26 : Holds (memoryWrite (grow (writeWord mem (64 : U256) (128 : U256)) [((64 : U256), (32 : U256))]) 64 ⟨(bufferRead (erc20CreationBytecode ++ tail) 2763 32).toArray⟩) 64 (wordBytes m26))
    (hk38 : Holds (writeWord (writeWord (memoryWrite (grow (writeWord mem (64 : U256) (128 : U256)) [((64 : U256), (32 : U256))]) 64 ⟨(bufferRead (erc20CreationBytecode ++ tail) 2763 32).toArray⟩) (0 : U256) msg.caller.toU256) (32 : U256) (0 : U256)) 0 kb38)
    (hks38 : kb38.size = 64)
    (hstatic : msg.isStatic = false)
    (hret : Holds (memoryWrite (grow (writeWord (writeWord (memoryWrite (grow (writeWord mem (64 : U256) (128 : U256)) [((64 : U256), (32 : U256))]) 64 ⟨(bufferRead (erc20CreationBytecode ++ tail) 2763 32).toArray⟩) (0 : U256) msg.caller.toU256) (32 : U256) (0 : U256)) [((0 : U256), (2708 : U256))]) 0 ⟨(bufferRead (erc20CreationBytecode ++ tail) 55 2708).toArray⟩) 0 out)
    (hretsize : out.size = 2708)
    (h : RD fork (erc20CreationBytecode ++ tail) msg g e0 9 (x0 :: R) mem rdata st C)
    : RDret fork msg e0 (sstoreState (sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb38)) m26) msg.currentTarget (U256.toBeBytes (2 : U256)) m26) out := by
  have r0 := h
  have d0 := Examples.ERC20.CreationBytecode.decodes_code tail hF (t := 9) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (128 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (64 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.mstoreW d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (32 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.push2 (2763 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (64 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := RD.genCodecopy r8 d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (64 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.mloadHolds d10.head hm26
  have d11 := d10.next 1 rfl
  have r12 := r11.dup1 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.caller d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push0 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.mstoreW d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.push0 d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (32 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.mstoreW d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (64 : U256) d18.head d18.data (by rd_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.push0 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.keccakHolds d20.head hk38 hks38 rfl
  have d21 := d20.next 1 rfl
  obtain ⟨C1, hC1, r22⟩ := r21.sstore d21.head hstatic
  have d22 := d21.next 1 rfl
  have r23 := r22.push1 (2 : U256) d22.head d22.data (by rd_ov)
  have d23 := d22.next 2 rfl
  obtain ⟨C2, hC2, r24⟩ := r23.sstore d23.head hstatic
  have d24 := d23.next 1 rfl
  have r25 := r24.push2 (2708 : U256) d24.head d24.data (by rd_ov)
  have d25 := d24.next 3 rfl
  have r26 := r25.push1 (55 : U256) d25.head d25.data (by rd_ov)
  have d26 := d25.next 2 rfl
  have r27 := r26.push0 d26.head (by rd_ov)
  have d27 := d26.next 1 rfl
  have r28 := RD.genCodecopy r27 d27.head
  have d28 := d27.next 1 rfl
  have r29 := r28.push2 (2708 : U256) d28.head d28.data (by rd_ov)
  have d29 := d28.next 3 rfl
  have r30 := r29.push0 d29.head (by rd_ov)
  have d30 := d29.next 1 rfl
  exact r30.retHolds d30.head hret hretsize

end Examples.ERC20.InitcodeBlocks
