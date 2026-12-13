import Reasoning.Reach
import Reasoning.Memory
import Reasoning.JumpDest
import Examples.SimpleAuction.CreationBytecode

namespace SimpleAuction.InitcodeBlocks

open EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `simpleAuctionInit_block_0_taken`. -/
abbrev simpleAuctionInit_block_0_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem simpleAuctionInit_block_0_taken (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork (simpleAuctionCreationBytecode ++ tail) msg g e0 0 R mem rdata st C)
    : RD fork (simpleAuctionCreationBytecode ++ tail) msg g e0 9 (simpleAuctionInit_block_0_taken_stack (msg := msg) (R := R)) mem rdata st (C + (21)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.CreationBytecode.decodes_code tail hF (t := 0) rfl
  have r1 := r0.callvalue d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (9 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.SimpleAuction.CreationBytecode.jumpdest_code tail (t := 9) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuctionInit_block_0_taken_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork (simpleAuctionCreationBytecode ++ tail) msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (simpleAuctionCreationBytecode ++ tail) msg g e0 9 (simpleAuctionInit_block_0_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuctionInit_block_0_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `simpleAuctionInit_block_0_fallthrough`. -/
abbrev simpleAuctionInit_block_0_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem simpleAuctionInit_block_0_fallthrough (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork (simpleAuctionCreationBytecode ++ tail) msg g e0 0 R mem rdata st C)
    : RD fork (simpleAuctionCreationBytecode ++ tail) msg g e0 6 (simpleAuctionInit_block_0_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (21)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.CreationBytecode.decodes_code tail hF (t := 0) rfl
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
theorem simpleAuctionInit_block_0_fallthrough_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork (simpleAuctionCreationBytecode ++ tail) msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (simpleAuctionCreationBytecode ++ tail) msg g e0 6 (simpleAuctionInit_block_0_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuctionInit_block_0_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 6. -/
theorem simpleAuctionInit_block_6 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (simpleAuctionCreationBytecode ++ tail) msg g e0 6 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.CreationBytecode.decodes_code tail hF (t := 0) rfl).drop 5 6 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `simpleAuctionInit_block_9_taken`. -/
abbrev simpleAuctionInit_block_9_taken_stack {R : List U256} : List U256 :=
  R

/-- Final memory for bytecode block summary `simpleAuctionInit_block_9_taken`. -/
abbrev simpleAuctionInit_block_9_taken_memory {tail : ByteArray} {mem : ByteArray} : ByteArray :=
  (memoryWrite (grow (memoryWrite (grow mem [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (simpleAuctionCreationBytecode ++ tail) 1194 32).toArray⟩) [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (simpleAuctionCreationBytecode ++ tail) 1162 32).toArray⟩)

/-- Automatically generated RD summary for bytecode block at pc 9. -/
theorem simpleAuctionInit_block_9_taken (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m19 m81 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm19 : Holds (memoryWrite (grow mem [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (simpleAuctionCreationBytecode ++ tail) 1194 32).toArray⟩) 0 (wordBytes m19))
    (hstatic : msg.isStatic = false)
    (hm81 : Holds (memoryWrite (grow (memoryWrite (grow mem [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (simpleAuctionCreationBytecode ++ tail) 1194 32).toArray⟩) [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (simpleAuctionCreationBytecode ++ tail) 1162 32).toArray⟩) 0 (wordBytes m81))
    (hcond : (lessThan (m81 + msg.blockEnv.timestamp) msg.blockEnv.timestamp) ≠ 0)
    (h : RD fork (simpleAuctionCreationBytecode ++ tail) msg g e0 9 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork (simpleAuctionCreationBytecode ++ tail) msg g e0 111 (simpleAuctionInit_block_9_taken_stack (R := R)) (simpleAuctionInit_block_9_taken_memory (tail := tail) (mem := mem)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes (0 : U256)) (bitwiseOr (bitwiseAnd (bitwiseNot (0xffffffffffffffffffffffffffffffffffffffff : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (0 : U256)))) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) m19))) C' := by
  have r0 := h
  have d0 := Examples.SimpleAuction.CreationBytecode.decodes_code tail hF (t := 9) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (32 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push2 (1194 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push0 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genCodecopy r5 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.mloadHolds d7.head hm19
  have d8 := d7.next 1 rfl
  have r9 := r8.dup1 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 21 rfl
  have r11 := r10.and d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push0 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  obtain ⟨C1, hC1, r13⟩ := r12.sload d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 21 rfl
  have r15 := r14.not d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.and d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.or d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.swap1 d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.pop d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.push0 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  obtain ⟨C2, hC2, r21⟩ := r20.sstore d20.head hstatic
  have d21 := d20.next 1 rfl
  have r22 := r21.push1 (32 : U256) d21.head d21.data (by rd_ov)
  have d22 := d21.next 2 rfl
  have r23 := r22.push2 (1162 : U256) d22.head d22.data (by rd_ov)
  have d23 := d22.next 3 rfl
  have r24 := r23.push0 d23.head (by rd_ov)
  have d24 := d23.next 1 rfl
  have r25 := RD.genCodecopy r24 d24.head
  have d25 := d24.next 1 rfl
  have r26 := r25.push0 d25.head (by rd_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.mloadHolds d26.head hm81
  have d27 := d26.next 1 rfl
  have r28 := r27.timestamp d27.head (by rd_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.dup1 d28.head (by rd_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.dup3 d29.head (by rd_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.add d30.head
  have d31 := d30.next 1 rfl
  have r32 := r31.lt d31.head
  have d32 := d31.next 1 rfl
  have r33 := r32.swap1 d32.head
  have d33 := d32.next 1 rfl
  have r34 := r33.pop d33.head
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (111 : U256) d34.head d34.data (by rd_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.jumpiT d35.head hcond (Examples.SimpleAuction.CreationBytecode.jumpdest_code tail (t := 111) rfl rfl)
  exact ⟨_, by omega, r36⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuctionInit_block_9_taken_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m19 m81 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm19 : Holds (memoryWrite (grow mem [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (simpleAuctionCreationBytecode ++ tail) 1194 32).toArray⟩) 0 (wordBytes m19))
    (hstatic : msg.isStatic = false)
    (hm81 : Holds (memoryWrite (grow (memoryWrite (grow mem [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (simpleAuctionCreationBytecode ++ tail) 1194 32).toArray⟩) [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (simpleAuctionCreationBytecode ++ tail) 1162 32).toArray⟩) 0 (wordBytes m81))
    (hcond : (lessThan (m81 + msg.blockEnv.timestamp) msg.blockEnv.timestamp) ≠ 0)
    (h : RD fork (simpleAuctionCreationBytecode ++ tail) msg g e0 9 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (simpleAuctionCreationBytecode ++ tail) msg g e0 111 (simpleAuctionInit_block_9_taken_stack (R := R)) (simpleAuctionInit_block_9_taken_memory (tail := tail) (mem := mem)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes (0 : U256)) (bitwiseOr (bitwiseAnd (bitwiseNot (0xffffffffffffffffffffffffffffffffffffffff : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (0 : U256)))) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) m19))) C' := by
  obtain ⟨C, -, h⟩ := simpleAuctionInit_block_9_taken hF hstack hm19 hstatic hm81 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `simpleAuctionInit_block_9_fallthrough`. -/
abbrev simpleAuctionInit_block_9_fallthrough_stack {R : List U256} : List U256 :=
  R

/-- Final memory for bytecode block summary `simpleAuctionInit_block_9_fallthrough`. -/
abbrev simpleAuctionInit_block_9_fallthrough_memory {tail : ByteArray} {mem : ByteArray} : ByteArray :=
  (memoryWrite (grow (memoryWrite (grow mem [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (simpleAuctionCreationBytecode ++ tail) 1194 32).toArray⟩) [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (simpleAuctionCreationBytecode ++ tail) 1162 32).toArray⟩)

/-- Automatically generated RD summary for bytecode block at pc 9. -/
theorem simpleAuctionInit_block_9_fallthrough (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m19 m81 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm19 : Holds (memoryWrite (grow mem [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (simpleAuctionCreationBytecode ++ tail) 1194 32).toArray⟩) 0 (wordBytes m19))
    (hstatic : msg.isStatic = false)
    (hm81 : Holds (memoryWrite (grow (memoryWrite (grow mem [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (simpleAuctionCreationBytecode ++ tail) 1194 32).toArray⟩) [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (simpleAuctionCreationBytecode ++ tail) 1162 32).toArray⟩) 0 (wordBytes m81))
    (hcond : (lessThan (m81 + msg.blockEnv.timestamp) msg.blockEnv.timestamp) = 0)
    (h : RD fork (simpleAuctionCreationBytecode ++ tail) msg g e0 9 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork (simpleAuctionCreationBytecode ++ tail) msg g e0 92 (simpleAuctionInit_block_9_fallthrough_stack (R := R)) (simpleAuctionInit_block_9_fallthrough_memory (tail := tail) (mem := mem)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes (0 : U256)) (bitwiseOr (bitwiseAnd (bitwiseNot (0xffffffffffffffffffffffffffffffffffffffff : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (0 : U256)))) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) m19))) C' := by
  have r0 := h
  have d0 := Examples.SimpleAuction.CreationBytecode.decodes_code tail hF (t := 9) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (32 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push2 (1194 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push0 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genCodecopy r5 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.mloadHolds d7.head hm19
  have d8 := d7.next 1 rfl
  have r9 := r8.dup1 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 21 rfl
  have r11 := r10.and d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push0 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  obtain ⟨C1, hC1, r13⟩ := r12.sload d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 21 rfl
  have r15 := r14.not d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.and d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.or d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.swap1 d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.pop d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.push0 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  obtain ⟨C2, hC2, r21⟩ := r20.sstore d20.head hstatic
  have d21 := d20.next 1 rfl
  have r22 := r21.push1 (32 : U256) d21.head d21.data (by rd_ov)
  have d22 := d21.next 2 rfl
  have r23 := r22.push2 (1162 : U256) d22.head d22.data (by rd_ov)
  have d23 := d22.next 3 rfl
  have r24 := r23.push0 d23.head (by rd_ov)
  have d24 := d23.next 1 rfl
  have r25 := RD.genCodecopy r24 d24.head
  have d25 := d24.next 1 rfl
  have r26 := r25.push0 d25.head (by rd_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.mloadHolds d26.head hm81
  have d27 := d26.next 1 rfl
  have r28 := r27.timestamp d27.head (by rd_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.dup1 d28.head (by rd_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.dup3 d29.head (by rd_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.add d30.head
  have d31 := d30.next 1 rfl
  have r32 := r31.lt d31.head
  have d32 := d31.next 1 rfl
  have r33 := r32.swap1 d32.head
  have d33 := d32.next 1 rfl
  have r34 := r33.pop d33.head
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (111 : U256) d34.head d34.data (by rd_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.jumpiNT d35.head hcond
  exact ⟨_, by omega, r36⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuctionInit_block_9_fallthrough_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m19 m81 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm19 : Holds (memoryWrite (grow mem [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (simpleAuctionCreationBytecode ++ tail) 1194 32).toArray⟩) 0 (wordBytes m19))
    (hstatic : msg.isStatic = false)
    (hm81 : Holds (memoryWrite (grow (memoryWrite (grow mem [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (simpleAuctionCreationBytecode ++ tail) 1194 32).toArray⟩) [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (simpleAuctionCreationBytecode ++ tail) 1162 32).toArray⟩) 0 (wordBytes m81))
    (hcond : (lessThan (m81 + msg.blockEnv.timestamp) msg.blockEnv.timestamp) = 0)
    (h : RD fork (simpleAuctionCreationBytecode ++ tail) msg g e0 9 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (simpleAuctionCreationBytecode ++ tail) msg g e0 92 (simpleAuctionInit_block_9_fallthrough_stack (R := R)) (simpleAuctionInit_block_9_fallthrough_memory (tail := tail) (mem := mem)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes (0 : U256)) (bitwiseOr (bitwiseAnd (bitwiseNot (0xffffffffffffffffffffffffffffffffffffffff : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (0 : U256)))) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) m19))) C' := by
  obtain ⟨C, -, h⟩ := simpleAuctionInit_block_9_fallthrough hF hstack hm19 hstatic hm81 hcond h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 92. -/
theorem simpleAuctionInit_block_92 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m93 : U256} {out : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hm93 : Holds mem 0 (wordBytes m93))
    (hstatic : msg.isStatic = false)
    (hret : Holds (memoryWrite (grow mem [((0 : U256), (1047 : U256))]) 0 ⟨(bufferRead (simpleAuctionCreationBytecode ++ tail) 115 1047).toArray⟩) 0 out)
    (hretsize : out.size = 1047)
    (h : RD fork (simpleAuctionCreationBytecode ++ tail) msg g e0 92 R mem rdata st C)
    : RDret fork msg e0 (sstoreState st msg.currentTarget (U256.toBeBytes (1 : U256)) (msg.blockEnv.timestamp + m93)) out := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.CreationBytecode.decodes_code tail hF (t := 9) rfl).drop 36 92 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.mloadHolds d1.head hm93
  have d2 := d1.next 1 rfl
  have r3 := r2.timestamp d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (1 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  obtain ⟨C1, hC1, r6⟩ := r5.sstore d5.head hstatic
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (1047 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (115 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push0 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genCodecopy r9 d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (1047 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.push0 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  exact r12.retHolds d12.head hret hretsize

/-- Automatically generated RD summary for bytecode block at pc 111. -/
theorem simpleAuctionInit_block_111 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (simpleAuctionCreationBytecode ++ tail) msg g e0 111 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.SimpleAuction.CreationBytecode.decodes_code tail hF (t := 111) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head

end SimpleAuction.InitcodeBlocks
