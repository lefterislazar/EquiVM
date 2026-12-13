import Reasoning.Reach
import Reasoning.Memory
import Reasoning.JumpDest
import Examples.SimpleAuction.Bytecode

namespace SimpleAuction.RuntimeBlocks

open EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

set_option maxRecDepth 10000

/-- Automatically generated RD summary for bytecode block at pc 326. -/
theorem simpleAuction_block_326_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (isZero (greaterThan msg.blockEnv.timestamp (st.getStorage msg.currentTarget (U256.toBeBytes (1 : U256))))) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 326 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork simpleAuctionBytecode msg g e0 361 R mem rdata st C' := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 326) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.timestamp d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.gt d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (361 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 361) rfl rfl)
  exact ⟨_, by omega, r8⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_326_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (isZero (greaterThan msg.blockEnv.timestamp (st.getStorage msg.currentTarget (U256.toBeBytes (1 : U256))))) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 326 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 361 R mem rdata st C' := by
  obtain ⟨C, -, h⟩ := simpleAuction_block_326_taken hF hstack hcond h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 326. -/
theorem simpleAuction_block_326_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (isZero (greaterThan msg.blockEnv.timestamp (st.getStorage msg.currentTarget (U256.toBeBytes (1 : U256))))) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 326 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork simpleAuctionBytecode msg g e0 337 R mem rdata st C' := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 326) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.timestamp d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.gt d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (361 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond
  exact ⟨_, by omega, r8⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_326_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (isZero (greaterThan msg.blockEnv.timestamp (st.getStorage msg.currentTarget (U256.toBeBytes (1 : U256))))) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 326 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 337 R mem rdata st C' := by
  obtain ⟨C, -, h⟩ := simpleAuction_block_326_fallthrough hF hstack hcond h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 337. -/
theorem simpleAuction_block_337 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m339 m355 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm339 : Holds mem 64 (wordBytes m339))
    (hm355 : Holds (writeWord mem m339 (bitwiseShl (224 : U256) (3492706125 : U256))) 64 (wordBytes m355))
    (h : RD fork simpleAuctionBytecode msg g e0 337 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 326) rfl).drop 8 337 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mloadHolds d1.head hm339
  have d2 := d1.next 1 rfl
  have r3 := r2.push4 (3492706125 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 5 rfl
  have r4 := r3.push1 (224 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (4 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.add d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (64 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.mloadHolds d10.head hm355
  have d11 := d10.next 1 rfl
  have r12 := r11.dup1 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap2 d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.sub d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head
  have d15 := d14.next 1 rfl
  exact RD.genRev r15 d15.head

/-- Automatically generated RD summary for bytecode block at pc 361. -/
theorem simpleAuction_block_361_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (greaterThan msg.value (st.getStorage msg.currentTarget (U256.toBeBytes (3 : U256)))) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 361 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork simpleAuctionBytecode msg g e0 410 R mem rdata st C' := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 361) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (3 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.gt d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (410 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 410) rfl rfl)
  exact ⟨_, by omega, r7⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_361_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (greaterThan msg.value (st.getStorage msg.currentTarget (U256.toBeBytes (3 : U256)))) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 361 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 410 R mem rdata st C' := by
  obtain ⟨C, -, h⟩ := simpleAuction_block_361_taken hF hstack hcond h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 361. -/
theorem simpleAuction_block_361_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (greaterThan msg.value (st.getStorage msg.currentTarget (U256.toBeBytes (3 : U256)))) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 361 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork simpleAuctionBytecode msg g e0 371 R mem rdata st C' := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 361) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (3 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.gt d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (410 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact ⟨_, by omega, r7⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_361_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (greaterThan msg.value (st.getStorage msg.currentTarget (U256.toBeBytes (3 : U256)))) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 361 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 371 R mem rdata st C' := by
  obtain ⟨C, -, h⟩ := simpleAuction_block_361_fallthrough hF hstack hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `simpleAuction_block_371`. -/
abbrev simpleAuction_block_371_stack {R : List U256} {m376 : U256} : List U256 :=
  (((32 : U256) + ((4 : U256) + m376)) :: R)

/-- Final memory for bytecode block summary `simpleAuction_block_371`. -/
abbrev simpleAuction_block_371_memory {msg : Message fork} {mem : ByteArray} {st : TransactionState} {m376 : U256} : ByteArray :=
  (writeWord (writeWord mem m376 (bitwiseShl (224 : U256) (1309852091 : U256))) ((4 : U256) + m376) (st.getStorage msg.currentTarget (U256.toBeBytes (3 : U256))))

/-- Automatically generated RD summary for bytecode block at pc 371. -/
theorem simpleAuction_block_371 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m376 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm376 : Holds mem 64 (wordBytes m376))
    (h : RD fork simpleAuctionBytecode msg g e0 371 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork simpleAuctionBytecode msg g e0 401 (simpleAuction_block_371_stack (R := R) (m376 := m376)) (simpleAuction_block_371_memory (msg := msg) (mem := mem) (st := st) (m376 := m376)) rdata st C' := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 361) rfl).drop 7 371 rfl
  have r1 := r0.push1 (3 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  obtain ⟨C1, hC1, r2⟩ := r1.sload d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (64 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.mloadHolds d3.head hm376
  have d4 := d3.next 1 rfl
  have r5 := r4.push4 (1309852091 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 5 rfl
  have r6 := r5.push1 (224 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shl d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.mstoreW d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (4 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.add d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (401 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.swap2 d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.dup2 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.mstoreW d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (32 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.add d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.swap1 d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.jump d18.head (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 401) rfl rfl)
  exact ⟨_, by omega, r19⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_371_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m376 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm376 : Holds mem 64 (wordBytes m376))
    (h : RD fork simpleAuctionBytecode msg g e0 371 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 401 (simpleAuction_block_371_stack (R := R) (m376 := m376)) (simpleAuction_block_371_memory (msg := msg) (mem := mem) (st := st) (m376 := m376)) rdata st C' := by
  obtain ⟨C, -, h⟩ := simpleAuction_block_371 hF hstack hm376 h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 401. -/
theorem simpleAuction_block_401 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m404 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm404 : Holds mem 64 (wordBytes m404))
    (h : RD fork simpleAuctionBytecode msg g e0 401 (x0 :: R) mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 401) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm404
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap2 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head
  have d7 := d6.next 1 rfl
  exact RD.genRev r7 d7.head

/-- Automatically generated RD summary for bytecode block at pc 410. -/
theorem simpleAuction_block_410_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (isZero (st.getStorage msg.currentTarget (U256.toBeBytes (3 : U256)))) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 410 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork simpleAuctionBytecode msg g e0 468 R mem rdata st C' := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 410) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (3 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (468 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 468) rfl rfl)
  exact ⟨_, by omega, r6⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_410_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (isZero (st.getStorage msg.currentTarget (U256.toBeBytes (3 : U256)))) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 410 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 468 R mem rdata st C' := by
  obtain ⟨C, -, h⟩ := simpleAuction_block_410_taken hF hstack hcond h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 410. -/
theorem simpleAuction_block_410_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (isZero (st.getStorage msg.currentTarget (U256.toBeBytes (3 : U256)))) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 410 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork simpleAuctionBytecode msg g e0 419 R mem rdata st C' := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 410) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (3 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (468 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact ⟨_, by omega, r6⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_410_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (isZero (st.getStorage msg.currentTarget (U256.toBeBytes (3 : U256)))) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 410 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 419 R mem rdata st C' := by
  obtain ⟨C, -, h⟩ := simpleAuction_block_410_fallthrough hF hstack hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `simpleAuction_block_419`. -/
abbrev simpleAuction_block_419_stack {msg : Message fork} {st : TransactionState} {R : List U256} {kb446 : ByteArray} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb446))) :: (st.getStorage msg.currentTarget (U256.toBeBytes (3 : U256))) :: (462 : U256) :: (0 : U256) :: (keccak kb446) :: (st.getStorage msg.currentTarget (U256.toBeBytes (3 : U256))) :: R)

/-- Final memory for bytecode block summary `simpleAuction_block_419`. -/
abbrev simpleAuction_block_419_memory {msg : Message fork} {mem : ByteArray} {st : TransactionState} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256))))) (32 : U256) (4 : U256))

/-- Automatically generated RD summary for bytecode block at pc 419. -/
theorem simpleAuction_block_419 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {kb446 : ByteArray}
    (hstack : R.length + 7 ≤ 1024)
    (hk446 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256))))) (32 : U256) (4 : U256)) 0 kb446)
    (hks446 : kb446.size = 64)
    (h : RD fork simpleAuctionBytecode msg g e0 419 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork simpleAuctionBytecode msg g e0 956 (simpleAuction_block_419_stack (msg := msg) (st := st) (R := R) (kb446 := kb446)) (simpleAuction_block_419_memory (msg := msg) (mem := mem) (st := st)) rdata st C' := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 410) rfl).drop 6 419 rfl
  have r1 := r0.push1 (3 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  obtain ⟨C1, hC1, r2⟩ := r1.sload d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (2 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  obtain ⟨C2, hC2, r4⟩ := r3.sload d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (1 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (1 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.push1 (160 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.shl d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.sub d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.and d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push0 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap1 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.dup2 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.mstoreW d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (4 : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.push1 (32 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.mstoreW d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (64 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.dup2 d18.head (by rd_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.keccakHolds d19.head hk446 hks446 rfl
  have d20 := d19.next 1 rfl
  have r21 := r20.dup1 d20.head (by rd_ov)
  have d21 := d20.next 1 rfl
  obtain ⟨C3, hC3, r22⟩ := r21.sload d21.head (by rd_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.swap1 d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.swap2 d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.swap1 d24.head
  have d25 := d24.next 1 rfl
  have r26 := r25.push2 (462 : U256) d25.head d25.data (by rd_ov)
  have d26 := d25.next 3 rfl
  have r27 := r26.swap1 d26.head
  have d27 := d26.next 1 rfl
  have r28 := r27.dup5 d27.head (by rd_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.swap1 d28.head
  have d29 := d28.next 1 rfl
  have r30 := r29.push2 (956 : U256) d29.head d29.data (by rd_ov)
  have d30 := d29.next 3 rfl
  have r31 := r30.jump d30.head (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 956) rfl rfl)
  exact ⟨_, by omega, r31⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_419_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {kb446 : ByteArray}
    (hstack : R.length + 7 ≤ 1024)
    (hk446 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256))))) (32 : U256) (4 : U256)) 0 kb446)
    (hks446 : kb446.size = 64)
    (h : RD fork simpleAuctionBytecode msg g e0 419 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 956 (simpleAuction_block_419_stack (msg := msg) (st := st) (R := R) (kb446 := kb446)) (simpleAuction_block_419_memory (msg := msg) (mem := mem) (st := st)) rdata st C' := by
  obtain ⟨C, -, h⟩ := simpleAuction_block_419 hF hstack hk446 hks446 h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `simpleAuction_block_462`. -/
abbrev simpleAuction_block_462_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 462. -/
theorem simpleAuction_block_462 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstatic : msg.isStatic = false)
    (h : RD fork simpleAuctionBytecode msg g e0 462 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork simpleAuctionBytecode msg g e0 468 (simpleAuction_block_462_stack (R := R)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x2) x0) C' := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 462) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head
  have d3 := d2.next 1 rfl
  obtain ⟨C1, hC1, r4⟩ := r3.sstore d3.head hstatic
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head
  exact ⟨_, by omega, r6⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_462_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstatic : msg.isStatic = false)
    (h : RD fork simpleAuctionBytecode msg g e0 462 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 468 (simpleAuction_block_462_stack (R := R)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x2) x0) C' := by
  obtain ⟨C, -, h⟩ := simpleAuction_block_462 hF hstatic h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `simpleAuction_block_468`. -/
abbrev simpleAuction_block_468_stack {R : List U256} : List U256 :=
  R

/-- Final memory for bytecode block summary `simpleAuction_block_468`. -/
abbrev simpleAuction_block_468_memory {msg : Message fork} {mem : ByteArray} {m499 : U256} {m548 : U256} : ByteArray :=
  (grow (writeWord (writeWord mem m499 msg.caller.toU256) (m499 + (32 : U256)) msg.value) [(m548, ((m499 + (64 : U256)) - m548))])

/-- Automatically generated RD summary for bytecode block at pc 468. -/
theorem simpleAuction_block_468 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m499 m548 : U256}
    (hstack : R.length + 6 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hm499 : Holds mem 64 (wordBytes m499))
    (hm548 : Holds (writeWord (writeWord mem m499 msg.caller.toU256) (m499 + (32 : U256)) msg.value) 64 (wordBytes m548))
    (hvalid : isValidJumpDest (validJumpDestinations simpleAuctionBytecode) x0.toNat = true)
    (h : RD fork simpleAuctionBytecode msg g e0 468 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork simpleAuctionBytecode msg g e0 x0.toNat (simpleAuction_block_468_stack (R := R)) (simpleAuction_block_468_memory (msg := msg) (mem := mem) (m499 := m499) (m548 := m548)) rdata (sstoreState (sstoreState st msg.currentTarget (U256.toBeBytes (2 : U256)) (bitwiseOr msg.caller.toU256 (bitwiseAnd (bitwiseNot ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))) (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))))) msg.currentTarget (U256.toBeBytes (3 : U256)) msg.value) C' := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 468) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (2 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨C1, hC1, r4⟩ := r3.sload d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (1 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (1 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.push1 (160 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.shl d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.sub d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.not d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.and d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.caller d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap1 d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.dup2 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.or d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.swap1 d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.swap2 d16.head
  have d17 := d16.next 1 rfl
  obtain ⟨C2, hC2, r18⟩ := r17.sstore d17.head hstatic
  have d18 := d17.next 1 rfl
  have r19 := r18.callvalue d18.head (by rd_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push1 (3 : U256) d19.head d19.data (by rd_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.dup2 d20.head (by rd_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.swap1 d21.head
  have d22 := d21.next 1 rfl
  obtain ⟨C3, hC3, r23⟩ := r22.sstore d22.head hstatic
  have d23 := d22.next 1 rfl
  have r24 := r23.push1 (64 : U256) d23.head d23.data (by rd_ov)
  have d24 := d23.next 2 rfl
  have r25 := r24.dup1 d24.head (by rd_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.mloadHolds d25.head hm499
  have d26 := d25.next 1 rfl
  have r27 := r26.swap3 d26.head
  have d27 := d26.next 1 rfl
  have r28 := r27.dup4 d27.head (by rd_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.mstoreW d28.head
  have d29 := d28.next 1 rfl
  have r30 := r29.push1 (32 : U256) d29.head d29.data (by rd_ov)
  have d30 := d29.next 2 rfl
  have r31 := r30.dup4 d30.head (by rd_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.add d31.head
  have d32 := d31.next 1 rfl
  have r33 := r32.swap2 d32.head
  have d33 := d32.next 1 rfl
  have r34 := r33.swap1 d33.head
  have d34 := d33.next 1 rfl
  have r35 := r34.swap2 d34.head
  have d35 := d34.next 1 rfl
  have r36 := r35.mstoreW d35.head
  have d36 := d35.next 1 rfl
  have r37 := r36.push32 (0xf4757a49b326036464bec6fe419a4ae38c8a02ce3e68bf0809674f6aab8ad300 : U256) d36.head d36.data (by rd_ov)
  have d37 := d36.next 33 rfl
  have r38 := r37.swap2 d37.head
  have d38 := d37.next 1 rfl
  have r39 := r38.add d38.head
  have d39 := d38.next 1 rfl
  have r40 := r39.push1 (64 : U256) d39.head d39.data (by rd_ov)
  have d40 := d39.next 2 rfl
  have r41 := r40.mloadHolds d40.head hm548
  have d41 := d40.next 1 rfl
  have r42 := r41.dup1 d41.head (by rd_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.swap2 d42.head
  have d43 := d42.next 1 rfl
  have r44 := r43.sub d43.head
  have d44 := d43.next 1 rfl
  have r45 := r44.swap1 d44.head
  have d45 := d44.next 1 rfl
  have r46 := r45.log1 d45.head hstatic
  have d46 := d45.next 1 rfl
  have r47 := r46.jump d46.head hvalid
  exact ⟨_, by omega, r47⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_468_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m499 m548 : U256}
    (hstack : R.length + 6 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hm499 : Holds mem 64 (wordBytes m499))
    (hm548 : Holds (writeWord (writeWord mem m499 msg.caller.toU256) (m499 + (32 : U256)) msg.value) 64 (wordBytes m548))
    (hvalid : isValidJumpDest (validJumpDestinations simpleAuctionBytecode) x0.toNat = true)
    (h : RD fork simpleAuctionBytecode msg g e0 468 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 x0.toNat (simpleAuction_block_468_stack (R := R)) (simpleAuction_block_468_memory (msg := msg) (mem := mem) (m499 := m499) (m548 := m548)) rdata (sstoreState (sstoreState st msg.currentTarget (U256.toBeBytes (2 : U256)) (bitwiseOr msg.caller.toU256 (bitwiseAnd (bitwiseNot ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))) (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))))) msg.currentTarget (U256.toBeBytes (3 : U256)) msg.value) C' := by
  obtain ⟨C, -, h⟩ := simpleAuction_block_468 hF hstack hstatic hm499 hm548 hvalid h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 555. -/
theorem simpleAuction_block_555_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (isZero (lessThan msg.blockEnv.timestamp (st.getStorage msg.currentTarget (U256.toBeBytes (1 : U256))))) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 555 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork simpleAuctionBytecode msg g e0 590 R mem rdata st C' := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 555) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.timestamp d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.lt d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (590 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 590) rfl rfl)
  exact ⟨_, by omega, r8⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_555_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (isZero (lessThan msg.blockEnv.timestamp (st.getStorage msg.currentTarget (U256.toBeBytes (1 : U256))))) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 555 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 590 R mem rdata st C' := by
  obtain ⟨C, -, h⟩ := simpleAuction_block_555_taken hF hstack hcond h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 555. -/
theorem simpleAuction_block_555_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (isZero (lessThan msg.blockEnv.timestamp (st.getStorage msg.currentTarget (U256.toBeBytes (1 : U256))))) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 555 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork simpleAuctionBytecode msg g e0 566 R mem rdata st C' := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 555) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.timestamp d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.lt d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (590 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond
  exact ⟨_, by omega, r8⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_555_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (isZero (lessThan msg.blockEnv.timestamp (st.getStorage msg.currentTarget (U256.toBeBytes (1 : U256))))) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 555 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 566 R mem rdata st C' := by
  obtain ⟨C, -, h⟩ := simpleAuction_block_555_fallthrough hF hstack hcond h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 566. -/
theorem simpleAuction_block_566 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m568 m584 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm568 : Holds mem 64 (wordBytes m568))
    (hm584 : Holds (writeWord mem m568 (bitwiseShl (228 : U256) (72150569 : U256))) 64 (wordBytes m584))
    (h : RD fork simpleAuctionBytecode msg g e0 566 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 555) rfl).drop 8 566 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mloadHolds d1.head hm568
  have d2 := d1.next 1 rfl
  have r3 := r2.push4 (72150569 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 5 rfl
  have r4 := r3.push1 (228 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (4 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.add d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (64 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.mloadHolds d10.head hm584
  have d11 := d10.next 1 rfl
  have r12 := r11.dup1 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap2 d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.sub d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head
  have d15 := d14.next 1 rfl
  exact RD.genRev r15 d15.head

/-- Automatically generated RD summary for bytecode block at pc 590. -/
theorem simpleAuction_block_590_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (isZero (bitwiseAnd (255 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256))))) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 590 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork simpleAuctionBytecode msg g e0 626 R mem rdata st C' := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 590) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (5 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (255 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.and d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (626 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 626) rfl rfl)
  exact ⟨_, by omega, r8⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_590_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (isZero (bitwiseAnd (255 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256))))) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 590 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 626 R mem rdata st C' := by
  obtain ⟨C, -, h⟩ := simpleAuction_block_590_taken hF hstack hcond h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 590. -/
theorem simpleAuction_block_590_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (isZero (bitwiseAnd (255 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256))))) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 590 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork simpleAuctionBytecode msg g e0 602 R mem rdata st C' := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 590) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (5 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (255 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.and d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (626 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond
  exact ⟨_, by omega, r8⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_590_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (isZero (bitwiseAnd (255 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256))))) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 590 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 602 R mem rdata st C' := by
  obtain ⟨C, -, h⟩ := simpleAuction_block_590_fallthrough hF hstack hcond h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 602. -/
theorem simpleAuction_block_602 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m604 m620 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm604 : Holds mem 64 (wordBytes m604))
    (hm620 : Holds (writeWord mem m604 (bitwiseShl (227 : U256) (205126559 : U256))) 64 (wordBytes m620))
    (h : RD fork simpleAuctionBytecode msg g e0 602 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 590) rfl).drop 8 602 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mloadHolds d1.head hm604
  have d2 := d1.next 1 rfl
  have r3 := r2.push4 (205126559 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 5 rfl
  have r4 := r3.push1 (227 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (4 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.add d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (64 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.mloadHolds d10.head hm620
  have d11 := d10.next 1 rfl
  have r12 := r11.dup1 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap2 d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.sub d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head
  have d15 := d14.next 1 rfl
  exact RD.genRev r15 d15.head

/-- Final stack for bytecode block summary `simpleAuction_block_626`. -/
abbrev simpleAuction_block_626_stack {msg : Message fork} {st : TransactionState} {R : List U256} {m722 : U256} : List U256 :=
  ((0 : U256) :: m722 :: (0 : U256) :: m722 :: ((sstoreState st msg.currentTarget (U256.toBeBytes (5 : U256)) (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256)))))).getStorage msg.currentTarget (U256.toBeBytes (3 : U256))) :: (bitwiseAnd ((sstoreState st msg.currentTarget (U256.toBeBytes (5 : U256)) (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256)))))).getStorage msg.currentTarget (U256.toBeBytes (0 : U256))) ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))) :: (0 : U256) :: R)

/-- Final memory for bytecode block summary `simpleAuction_block_626`. -/
abbrev simpleAuction_block_626_memory {msg : Message fork} {mem : ByteArray} {st : TransactionState} {m649 : U256} {m708 : U256} : ByteArray :=
  (grow (writeWord (writeWord mem m649 (bitwiseAnd ((sstoreState st msg.currentTarget (U256.toBeBytes (5 : U256)) (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256)))))).getStorage msg.currentTarget (U256.toBeBytes (2 : U256))) ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) (m649 + (32 : U256)) ((sstoreState st msg.currentTarget (U256.toBeBytes (5 : U256)) (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256)))))).getStorage msg.currentTarget (U256.toBeBytes (3 : U256)))) [(m708, ((m649 + (64 : U256)) - m708))])

/-- Automatically generated RD summary for bytecode block at pc 626. -/
theorem simpleAuction_block_626 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m649 m708 m722 : U256}
    (hstack : R.length + 7 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hm649 : Holds mem 64 (wordBytes m649))
    (hm708 : Holds (writeWord (writeWord mem m649 (bitwiseAnd ((sstoreState st msg.currentTarget (U256.toBeBytes (5 : U256)) (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256)))))).getStorage msg.currentTarget (U256.toBeBytes (2 : U256))) ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) (m649 + (32 : U256)) ((sstoreState st msg.currentTarget (U256.toBeBytes (5 : U256)) (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256)))))).getStorage msg.currentTarget (U256.toBeBytes (3 : U256)))) 64 (wordBytes m708))
    (hm722 : Holds (grow (writeWord (writeWord mem m649 (bitwiseAnd ((sstoreState st msg.currentTarget (U256.toBeBytes (5 : U256)) (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256)))))).getStorage msg.currentTarget (U256.toBeBytes (2 : U256))) ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) (m649 + (32 : U256)) ((sstoreState st msg.currentTarget (U256.toBeBytes (5 : U256)) (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256)))))).getStorage msg.currentTarget (U256.toBeBytes (3 : U256)))) [(m708, ((m649 + (64 : U256)) - m708))]) 64 (wordBytes m722))
    (h : RD fork simpleAuctionBytecode msg g e0 626 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork simpleAuctionBytecode msg g e0 738 (simpleAuction_block_626_stack (msg := msg) (st := st) (R := R) (m722 := m722)) (simpleAuction_block_626_memory (msg := msg) (mem := mem) (st := st) (m649 := m649) (m708 := m708)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes (5 : U256)) (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256)))))) C' := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 626) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (5 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨C1, hC1, r4⟩ := r3.sload d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (255 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.not d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.and d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (1 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.or d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.swap1 d9.head
  have d10 := d9.next 1 rfl
  obtain ⟨C2, hC2, r11⟩ := r10.sstore d10.head hstatic
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (2 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 2 rfl
  obtain ⟨C3, hC3, r13⟩ := r12.sload d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (3 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  obtain ⟨C4, hC4, r15⟩ := r14.sload d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (64 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.dup1 d16.head (by rd_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.mloadHolds d17.head hm649
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (1 : U256) d18.head d18.data (by rd_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.push1 (1 : U256) d19.head d19.data (by rd_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.push1 (160 : U256) d20.head d20.data (by rd_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.shl d21.head
  have d22 := d21.next 1 rfl
  have r23 := r22.sub d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.swap1 d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.swap4 d24.head
  have d25 := d24.next 1 rfl
  have r26 := r25.and d25.head
  have d26 := d25.next 1 rfl
  have r27 := r26.dup4 d26.head (by rd_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.mstoreW d27.head
  have d28 := d27.next 1 rfl
  have r29 := r28.push1 (32 : U256) d28.head d28.data (by rd_ov)
  have d29 := d28.next 2 rfl
  have r30 := r29.dup4 d29.head (by rd_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.add d30.head
  have d31 := d30.next 1 rfl
  have r32 := r31.swap2 d31.head
  have d32 := d31.next 1 rfl
  have r33 := r32.swap1 d32.head
  have d33 := d32.next 1 rfl
  have r34 := r33.swap2 d33.head
  have d34 := d33.next 1 rfl
  have r35 := r34.mstoreW d34.head
  have d35 := d34.next 1 rfl
  have r36 := r35.push32 (0xdaec4582d5d9595688c8c98545fdd1c696d41c6aeaeb636737e84ed2f5c00eda : U256) d35.head d35.data (by rd_ov)
  have d36 := d35.next 33 rfl
  have r37 := r36.swap2 d36.head
  have d37 := d36.next 1 rfl
  have r38 := r37.add d37.head
  have d38 := d37.next 1 rfl
  have r39 := r38.push1 (64 : U256) d38.head d38.data (by rd_ov)
  have d39 := d38.next 2 rfl
  have r40 := r39.mloadHolds d39.head hm708
  have d40 := d39.next 1 rfl
  have r41 := r40.dup1 d40.head (by rd_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.swap2 d41.head
  have d42 := d41.next 1 rfl
  have r43 := r42.sub d42.head
  have d43 := d42.next 1 rfl
  have r44 := r43.swap1 d43.head
  have d44 := d43.next 1 rfl
  have r45 := r44.log1 d44.head hstatic
  have d45 := d44.next 1 rfl
  have r46 := r45.push0 d45.head (by rd_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.dup1 d46.head (by rd_ov)
  have d47 := d46.next 1 rfl
  obtain ⟨C5, hC5, r48⟩ := r47.sload d47.head (by rd_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.push1 (3 : U256) d48.head d48.data (by rd_ov)
  have d49 := d48.next 2 rfl
  obtain ⟨C6, hC6, r50⟩ := r49.sload d49.head (by rd_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.push1 (64 : U256) d50.head d50.data (by rd_ov)
  have d51 := d50.next 2 rfl
  have r52 := r51.mloadHolds d51.head hm722
  have d52 := d51.next 1 rfl
  have r53 := r52.push1 (1 : U256) d52.head d52.data (by rd_ov)
  have d53 := d52.next 2 rfl
  have r54 := r53.push1 (1 : U256) d53.head d53.data (by rd_ov)
  have d54 := d53.next 2 rfl
  have r55 := r54.push1 (160 : U256) d54.head d54.data (by rd_ov)
  have d55 := d54.next 2 rfl
  have r56 := r55.shl d55.head
  have d56 := d55.next 1 rfl
  have r57 := r56.sub d56.head
  have d57 := d56.next 1 rfl
  have r58 := r57.swap1 d57.head
  have d58 := d57.next 1 rfl
  have r59 := r58.swap3 d58.head
  have d59 := d58.next 1 rfl
  have r60 := r59.and d59.head
  have d60 := d59.next 1 rfl
  have r61 := r60.swap2 d60.head
  have d61 := d60.next 1 rfl
  have r62 := r61.dup4 d61.head (by rd_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.dup2 d62.head (by rd_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.dup2 d63.head (by rd_ov)
  exact ⟨_, by omega, r64⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_626_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m649 m708 m722 : U256}
    (hstack : R.length + 7 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hm649 : Holds mem 64 (wordBytes m649))
    (hm708 : Holds (writeWord (writeWord mem m649 (bitwiseAnd ((sstoreState st msg.currentTarget (U256.toBeBytes (5 : U256)) (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256)))))).getStorage msg.currentTarget (U256.toBeBytes (2 : U256))) ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) (m649 + (32 : U256)) ((sstoreState st msg.currentTarget (U256.toBeBytes (5 : U256)) (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256)))))).getStorage msg.currentTarget (U256.toBeBytes (3 : U256)))) 64 (wordBytes m708))
    (hm722 : Holds (grow (writeWord (writeWord mem m649 (bitwiseAnd ((sstoreState st msg.currentTarget (U256.toBeBytes (5 : U256)) (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256)))))).getStorage msg.currentTarget (U256.toBeBytes (2 : U256))) ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) (m649 + (32 : U256)) ((sstoreState st msg.currentTarget (U256.toBeBytes (5 : U256)) (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256)))))).getStorage msg.currentTarget (U256.toBeBytes (3 : U256)))) [(m708, ((m649 + (64 : U256)) - m708))]) 64 (wordBytes m722))
    (h : RD fork simpleAuctionBytecode msg g e0 626 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 738 (simpleAuction_block_626_stack (msg := msg) (st := st) (R := R) (m722 := m722)) (simpleAuction_block_626_memory (msg := msg) (mem := mem) (st := st) (m649 := m649) (m708 := m708)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes (5 : U256)) (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256)))))) C' := by
  obtain ⟨C, -, h⟩ := simpleAuction_block_626 hF hstack hstatic hm649 hm708 hm722 h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `simpleAuction_block_738`. -/
abbrev simpleAuction_block_738_stack {g : Nat} {C : Nat} {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {x5 : U256} {R : List U256} : List U256 :=
  ((BitVec.ofNat 256 (g - (C + (9) + 2))) :: x5 :: x4 :: x1 :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Automatically generated RD summary for bytecode block at pc 738. -/
theorem simpleAuction_block_738 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 738 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 742 (simpleAuction_block_738_stack (g := g) (C := C) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) mem rdata st (C + (11)) := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 626) rfl).drop 64 738 rfl
  have r1 := r0.dup2 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup6 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup8 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := (RD.normalizeCounters (C' := C + (9)) r3 (by omega)).gas d3.head (by rd_ov)
  exact RD.normalizeCounters r4 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_738_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 738 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 742 (simpleAuction_block_738_stack (g := g) (C := C) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_738 hF hstack h)

/- Unsupported instruction boundary at pc 742: call (0xf1). No RD transition is asserted. Summaries resume at pc 743 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `simpleAuction_block_743_taken`. -/
abbrev simpleAuction_block_743_taken_stack {rdata : ByteArray} {x0 : U256} {R : List U256} : List U256 :=
  ((BitVec.ofNat 256 rdata.size) :: (BitVec.ofNat 256 rdata.size) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 743. -/
theorem simpleAuction_block_743_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (equal (BitVec.ofNat 256 rdata.size) (0 : U256)) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 743 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 788 (simpleAuction_block_743_taken_stack (rdata := rdata) (x0 := x0) (R := R)) mem rdata st (C + (35)) := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 626) rfl).drop 69 743 rfl
  have r1 := r0.swap3 d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.returndatasize d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.eq d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (788 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiT d10.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 788) rfl rfl)
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_743_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (equal (BitVec.ofNat 256 rdata.size) (0 : U256)) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 743 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 788 (simpleAuction_block_743_taken_stack (rdata := rdata) (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_743_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `simpleAuction_block_743_fallthrough`. -/
abbrev simpleAuction_block_743_fallthrough_stack {rdata : ByteArray} {x0 : U256} {R : List U256} : List U256 :=
  ((BitVec.ofNat 256 rdata.size) :: (BitVec.ofNat 256 rdata.size) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 743. -/
theorem simpleAuction_block_743_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (equal (BitVec.ofNat 256 rdata.size) (0 : U256)) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 743 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 756 (simpleAuction_block_743_fallthrough_stack (rdata := rdata) (x0 := x0) (R := R)) mem rdata st (C + (35)) := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 626) rfl).drop 69 743 rfl
  have r1 := r0.swap3 d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.returndatasize d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.eq d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (788 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiNT d10.head hcond
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_743_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (equal (BitVec.ofNat 256 rdata.size) (0 : U256)) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 743 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 756 (simpleAuction_block_743_fallthrough_stack (rdata := rdata) (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_743_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `simpleAuction_block_756`. -/
abbrev simpleAuction_block_756_stack {x0 : U256} {R : List U256} {m758 : U256} : List U256 :=
  (x0 :: m758 :: R)

/-- Final memory for bytecode block summary `simpleAuction_block_756`. -/
abbrev simpleAuction_block_756_memory {mem : ByteArray} {rdata : ByteArray} {m758 : U256} : ByteArray :=
  (memoryWrite (grow (writeWord (writeWord mem (64 : U256) (m758 + (bitwiseAnd ((BitVec.ofNat 256 rdata.size) + (63 : U256)) (bitwiseNot (31 : U256))))) m758 (BitVec.ofNat 256 rdata.size)) [((m758 + (32 : U256)), (BitVec.ofNat 256 rdata.size))]) (m758 + (32 : U256)).toNat (memoryReadBytes rdata 0 (BitVec.ofNat 256 rdata.size).toNat))

/-- Automatically generated RD summary for bytecode block at pc 756. -/
theorem simpleAuction_block_756 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {m758 : U256}
    (hstack : R.length + 6 ≤ 1024)
    (hm758 : Holds mem 64 (wordBytes m758))
    (hguard783 : 0 + (BitVec.ofNat 256 rdata.size).toNat ≤ rdata.size)
    (h : RD fork simpleAuctionBytecode msg g e0 756 (x0 :: x1 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 793 (simpleAuction_block_756_stack (x0 := x0) (R := R) (m758 := m758)) (simpleAuction_block_756_memory (mem := mem) (rdata := rdata) (m758 := m758)) rdata st (C + (75 + growCost mem [((64 : U256), 32)] + growCost (writeWord mem (64 : U256) (m758 + (bitwiseAnd ((BitVec.ofNat 256 rdata.size) + (63 : U256)) (bitwiseNot (31 : U256))))) [(m758, 32)] + 3 * wordCount (BitVec.ofNat 256 rdata.size).toNat + growCost (writeWord (writeWord mem (64 : U256) (m758 + (bitwiseAnd ((BitVec.ofNat 256 rdata.size) + (63 : U256)) (bitwiseNot (31 : U256))))) m758 (BitVec.ofNat 256 rdata.size)) [((m758 + (32 : U256)), (BitVec.ofNat 256 rdata.size))])) := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 626) rfl).drop 80 756 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mloadHolds d1.head hm758
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (31 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.not d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (63 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.returndatasize d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.add d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.and d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup3 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.add d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (64 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.mstoreW d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.returndatasize d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup3 d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.mstoreW d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.returndatasize d17.head (by rd_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push0 d18.head (by rd_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push1 (32 : U256) d19.head d19.data (by rd_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.dup5 d20.head (by rd_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.add d21.head
  have d22 := d21.next 1 rfl
  have r23 := RD.genReturndatacopy r22 d22.head hguard783
  have d23 := d22.next 1 rfl
  have r24 := r23.push2 (793 : U256) d23.head d23.data (by rd_ov)
  have d24 := d23.next 3 rfl
  have r25 := r24.jump d24.head (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 793) rfl rfl)
  exact RD.normalizeCounters r25 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_756_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {m758 : U256}
    (hstack : R.length + 6 ≤ 1024)
    (hm758 : Holds mem 64 (wordBytes m758))
    (hguard783 : 0 + (BitVec.ofNat 256 rdata.size).toNat ≤ rdata.size)
    (h : RD fork simpleAuctionBytecode msg g e0 756 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 793 (simpleAuction_block_756_stack (x0 := x0) (R := R) (m758 := m758)) (simpleAuction_block_756_memory (mem := mem) (rdata := rdata) (m758 := m758)) rdata st C' := by
  exact RD.pack (simpleAuction_block_756 hF hstack hm758 hguard783 h)

/-- Final stack for bytecode block summary `simpleAuction_block_788`. -/
abbrev simpleAuction_block_788_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (96 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 788. -/
theorem simpleAuction_block_788 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 788 (x0 :: x1 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 793 (simpleAuction_block_788_stack (x0 := x0) (R := R)) mem rdata st (C + (9)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 788) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (96 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.swap2 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  exact RD.normalizeCounters r4 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_788_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 788 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 793 (simpleAuction_block_788_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_788 hF hstack h)

/-- Final stack for bytecode block summary `simpleAuction_block_793_taken`. -/
abbrev simpleAuction_block_793_taken_stack {x2 : U256} {R : List U256} : List U256 :=
  (x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 793. -/
theorem simpleAuction_block_793_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : x2 ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 793 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 806 (simpleAuction_block_793_taken_stack (x2 := x2) (R := R)) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 793) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (806 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 806) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_793_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : x2 ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 793 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 806 (simpleAuction_block_793_taken_stack (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_793_taken hF hstack hcond h)

end SimpleAuction.RuntimeBlocks
