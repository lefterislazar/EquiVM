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

/-- Final memory for bytecode block summary `simpleAuction_block_0_taken`. -/
abbrev simpleAuction_block_0_taken_memory {mem : ByteArray} : ByteArray :=
  (writeWord mem (64 : U256) (128 : U256))

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem simpleAuction_block_0_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 0 R mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 110 R (simpleAuction_block_0_taken_memory (mem := mem)) rdata st (C + (30 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 0) rfl
  have r1 := r0.push1 (128 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mstoreW d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (4 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.calldatasize d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.lt d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (110 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 110) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_0_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 110 R (simpleAuction_block_0_taken_memory (mem := mem)) rdata st C' := by
  exact RD.pack (simpleAuction_block_0_taken hF hstack hcond h)

/-- Final memory for bytecode block summary `simpleAuction_block_0_fallthrough`. -/
abbrev simpleAuction_block_0_fallthrough_memory {mem : ByteArray} : ByteArray :=
  (writeWord mem (64 : U256) (128 : U256))

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem simpleAuction_block_0_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 0 R mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 13 R (simpleAuction_block_0_fallthrough_memory (mem := mem)) rdata st (C + (30 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 0) rfl
  have r1 := r0.push1 (128 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mstoreW d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (4 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.calldatasize d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.lt d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (110 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_0_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 13 R (simpleAuction_block_0_fallthrough_memory (mem := mem)) rdata st C' := by
  exact RD.pack (simpleAuction_block_0_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `simpleAuction_block_13_taken`. -/
abbrev simpleAuction_block_13_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((bitwiseShr (224 : U256) (loadWord msg.data 0 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 13. -/
theorem simpleAuction_block_13_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (greaterThan (1020253707 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 13 R mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 76 (simpleAuction_block_13_taken_stack (msg := msg) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 0) rfl).drop 8 13 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.calldataload d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (224 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shr d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push4 (1020253707 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 5 rfl
  have r7 := r6.gt d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (76 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 76) rfl rfl)
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_13_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (greaterThan (1020253707 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 13 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 76 (simpleAuction_block_13_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_13_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `simpleAuction_block_13_fallthrough`. -/
abbrev simpleAuction_block_13_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((bitwiseShr (224 : U256) (loadWord msg.data 0 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 13. -/
theorem simpleAuction_block_13_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (greaterThan (1020253707 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 13 R mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 29 (simpleAuction_block_13_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 0) rfl).drop 8 13 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.calldataload d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (224 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shr d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push4 (1020253707 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 5 rfl
  have r7 := r6.gt d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (76 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_13_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (greaterThan (1020253707 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 13 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 29 (simpleAuction_block_13_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_13_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 29. -/
theorem simpleAuction_block_29_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1020253707 : U256) x0) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 29 (x0 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 203 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 0) rfl).drop 17 29 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (1020253707 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (203 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 203) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_29_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1020253707 : U256) x0) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 29 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 203 (x0 :: R) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_29_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 29. -/
theorem simpleAuction_block_29_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1020253707 : U256) x0) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 29 (x0 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 40 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 0) rfl).drop 17 29 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (1020253707 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (203 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_29_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1020253707 : U256) x0) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 29 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 40 (x0 :: R) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_29_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 40. -/
theorem simpleAuction_block_40_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1262787770 : U256) x0) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 40 (x0 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 239 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 0) rfl).drop 22 40 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (1262787770 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (239 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 239) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_40_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1262787770 : U256) x0) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 40 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 239 (x0 :: R) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_40_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 40. -/
theorem simpleAuction_block_40_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1262787770 : U256) x0) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 40 (x0 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 51 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 0) rfl).drop 22 40 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (1262787770 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (239 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_40_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1262787770 : U256) x0) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 40 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 51 (x0 :: R) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_40_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 51. -/
theorem simpleAuction_block_51_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2449015127 : U256) x0) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 51 (x0 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 274 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 0) rfl).drop 27 51 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (2449015127 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (274 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 274) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_51_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2449015127 : U256) x0) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 51 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 274 (x0 :: R) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_51_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 51. -/
theorem simpleAuction_block_51_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2449015127 : U256) x0) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 51 (x0 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 62 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 0) rfl).drop 27 51 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (2449015127 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (274 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_51_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2449015127 : U256) x0) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 51 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 62 (x0 :: R) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_51_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 62. -/
theorem simpleAuction_block_62_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (3581664889 : U256) x0) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 62 (x0 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 305 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 0) rfl).drop 32 62 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (3581664889 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (305 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 305) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_62_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (3581664889 : U256) x0) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 62 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 305 (x0 :: R) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_62_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 62. -/
theorem simpleAuction_block_62_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (3581664889 : U256) x0) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 62 (x0 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 73 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 0) rfl).drop 32 62 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (3581664889 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (305 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_62_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (3581664889 : U256) x0) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 62 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 73 (x0 :: R) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_62_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 73. -/
theorem simpleAuction_block_73 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 73 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 0) rfl).drop 37 73 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Automatically generated RD summary for bytecode block at pc 76. -/
theorem simpleAuction_block_76_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (429436655 : U256) x0) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 76 (x0 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 114 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 76) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push4 (429436655 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 5 rfl
  have r4 := r3.eq d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (114 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 114) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_76_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (429436655 : U256) x0) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 76 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 114 (x0 :: R) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_76_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 76. -/
theorem simpleAuction_block_76_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (429436655 : U256) x0) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 76 (x0 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 88 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 76) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push4 (429436655 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 5 rfl
  have r4 := r3.eq d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (114 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_76_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (429436655 : U256) x0) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 76 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 88 (x0 :: R) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_76_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 88. -/
theorem simpleAuction_block_88_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (707064940 : U256) x0) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 88 (x0 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 124 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 76) rfl).drop 6 88 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (707064940 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (124 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 124) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_88_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (707064940 : U256) x0) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 88 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 124 (x0 :: R) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_88_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 88. -/
theorem simpleAuction_block_88_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (707064940 : U256) x0) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 88 (x0 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 99 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 76) rfl).drop 6 88 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (707064940 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (124 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_88_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (707064940 : U256) x0) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 88 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 99 (x0 :: R) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_88_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 99. -/
theorem simpleAuction_block_99_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (951009005 : U256) x0) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 99 (x0 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 144 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 76) rfl).drop 11 99 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (951009005 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (144 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 144) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_99_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (951009005 : U256) x0) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 99 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 144 (x0 :: R) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_99_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 99. -/
theorem simpleAuction_block_99_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (951009005 : U256) x0) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 99 (x0 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 110 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 76) rfl).drop 11 99 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (951009005 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (144 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_99_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (951009005 : U256) x0) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 99 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 110 (x0 :: R) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_99_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 110. -/
theorem simpleAuction_block_110 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 110 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 110) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head

/-- Final stack for bytecode block summary `simpleAuction_block_114`. -/
abbrev simpleAuction_block_114_stack {R : List U256} : List U256 :=
  ((122 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 114. -/
theorem simpleAuction_block_114 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 114 R mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 326 (simpleAuction_block_114_stack (R := R)) mem rdata st (C + (15)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 114) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (122 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (326 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jump d3.head (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 326) rfl rfl)
  exact RD.normalizeCounters r4 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_114_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 114 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 326 (simpleAuction_block_114_stack (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_114 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 122. -/
theorem simpleAuction_block_122 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork simpleAuctionBytecode msg g e0 122 R mem rdata st C)
    : RDret fork msg e0 st .empty := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 122) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  exact r1.stop d1.head

/-- Final stack for bytecode block summary `simpleAuction_block_124_taken`. -/
abbrev simpleAuction_block_124_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 124. -/
theorem simpleAuction_block_124_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 124 R mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 135 (simpleAuction_block_124_taken_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 124) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (135 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 135) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_124_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 124 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 135 (simpleAuction_block_124_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_124_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `simpleAuction_block_124_fallthrough`. -/
abbrev simpleAuction_block_124_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 124. -/
theorem simpleAuction_block_124_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 124 R mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 132 (simpleAuction_block_124_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 124) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (135 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_124_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 124 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 132 (simpleAuction_block_124_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_124_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 132. -/
theorem simpleAuction_block_132 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 132 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 124) rfl).drop 6 132 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

end SimpleAuction.RuntimeBlocks
