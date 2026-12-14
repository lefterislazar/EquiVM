import Reasoning.Reach
import Reasoning.Memory
import Reasoning.JumpDest
import Examples.BlindAuction.Bytecode

namespace BlindAuction.RuntimeBlocks

open EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

set_option maxRecDepth 10000

/-- Final memory for bytecode block summary `blindAuction_block_0_taken`. -/
abbrev blindAuction_block_0_taken_memory {mem : ByteArray} : ByteArray :=
  (writeWord mem (64 : U256) (128 : U256))

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem blindAuction_block_0_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 0 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 154 R (blindAuction_block_0_taken_memory (mem := mem)) rdata st (C + (30 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 0) rfl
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
  have r7 := r6.push2 (154 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 154) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_0_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 154 R (blindAuction_block_0_taken_memory (mem := mem)) rdata st C' := by
  exact RD.pack (blindAuction_block_0_taken hF hstack hcond h)

/-- Final memory for bytecode block summary `blindAuction_block_0_fallthrough`. -/
abbrev blindAuction_block_0_fallthrough_memory {mem : ByteArray} : ByteArray :=
  (writeWord mem (64 : U256) (128 : U256))

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem blindAuction_block_0_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 0 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 13 R (blindAuction_block_0_fallthrough_memory (mem := mem)) rdata st (C + (30 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 0) rfl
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
  have r7 := r6.push2 (154 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_0_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 13 R (blindAuction_block_0_fallthrough_memory (mem := mem)) rdata st C' := by
  exact RD.pack (blindAuction_block_0_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_13_taken`. -/
abbrev blindAuction_block_13_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((bitwiseShr (224 : U256) (loadWord msg.data 0 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 13. -/
theorem blindAuction_block_13_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (greaterThan (1111171455 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 13 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 98 (blindAuction_block_13_taken_stack (msg := msg) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 0) rfl).drop 8 13 rfl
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
  have r6 := r5.push4 (1111171455 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 5 rfl
  have r7 := r6.gt d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (98 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 98) rfl rfl)
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_13_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (greaterThan (1111171455 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 13 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 98 (blindAuction_block_13_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_13_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_13_fallthrough`. -/
abbrev blindAuction_block_13_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((bitwiseShr (224 : U256) (loadWord msg.data 0 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 13. -/
theorem blindAuction_block_13_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (greaterThan (1111171455 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 13 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 29 (blindAuction_block_13_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 0) rfl).drop 8 13 rfl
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
  have r6 := r5.push4 (1111171455 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 5 rfl
  have r7 := r6.gt d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (98 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_13_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (greaterThan (1111171455 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 13 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 29 (blindAuction_block_13_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_13_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 29. -/
theorem blindAuction_block_29_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1111171455 : U256) x0) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 29 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 352 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 0) rfl).drop 17 29 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (1111171455 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (352 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 352) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_29_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1111171455 : U256) x0) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 29 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 352 (x0 :: R) mem rdata st C' := by
  exact RD.pack (blindAuction_block_29_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 29. -/
theorem blindAuction_block_29_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1111171455 : U256) x0) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 29 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 40 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 0) rfl).drop 17 29 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (1111171455 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (352 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_29_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1111171455 : U256) x0) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 29 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 40 (x0 :: R) mem rdata st C' := by
  exact RD.pack (blindAuction_block_29_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 40. -/
theorem blindAuction_block_40_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2416904202 : U256) x0) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 40 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 387 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 0) rfl).drop 22 40 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (2416904202 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (387 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 387) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_40_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2416904202 : U256) x0) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 40 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 387 (x0 :: R) mem rdata st C' := by
  exact RD.pack (blindAuction_block_40_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 40. -/
theorem blindAuction_block_40_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2416904202 : U256) x0) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 40 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 51 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 0) rfl).drop 22 40 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (2416904202 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (387 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_40_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2416904202 : U256) x0) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 40 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 51 (x0 :: R) mem rdata st C' := by
  exact RD.pack (blindAuction_block_40_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 51. -/
theorem blindAuction_block_51_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2449015127 : U256) x0) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 51 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 418 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 0) rfl).drop 27 51 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (2449015127 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (418 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 418) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_51_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2449015127 : U256) x0) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 51 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 418 (x0 :: R) mem rdata st C' := by
  exact RD.pack (blindAuction_block_51_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 51. -/
theorem blindAuction_block_51_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2449015127 : U256) x0) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 51 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 62 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 0) rfl).drop 27 51 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (2449015127 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (418 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_51_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2449015127 : U256) x0) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 51 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 62 (x0 :: R) mem rdata st C' := by
  exact RD.pack (blindAuction_block_51_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 62. -/
theorem blindAuction_block_62_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2507911648 : U256) x0) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 62 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 449 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 0) rfl).drop 32 62 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (2507911648 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (449 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 449) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_62_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2507911648 : U256) x0) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 62 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 449 (x0 :: R) mem rdata st C' := by
  exact RD.pack (blindAuction_block_62_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 62. -/
theorem blindAuction_block_62_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2507911648 : U256) x0) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 62 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 73 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 0) rfl).drop 32 62 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (2507911648 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (449 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_62_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2507911648 : U256) x0) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 62 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 73 (x0 :: R) mem rdata st C' := by
  exact RD.pack (blindAuction_block_62_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 73. -/
theorem blindAuction_block_73_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2800116855 : U256) x0) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 73 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 468 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 0) rfl).drop 37 73 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (2800116855 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (468 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 468) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_73_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2800116855 : U256) x0) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 73 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 468 (x0 :: R) mem rdata st C' := by
  exact RD.pack (blindAuction_block_73_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 73. -/
theorem blindAuction_block_73_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2800116855 : U256) x0) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 73 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 84 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 0) rfl).drop 37 73 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (2800116855 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (468 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_73_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2800116855 : U256) x0) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 73 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 84 (x0 :: R) mem rdata st C' := by
  exact RD.pack (blindAuction_block_73_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 84. -/
theorem blindAuction_block_84_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (3581664889 : U256) x0) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 84 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 489 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 0) rfl).drop 42 84 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (3581664889 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (489 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 489) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_84_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (3581664889 : U256) x0) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 84 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 489 (x0 :: R) mem rdata st C' := by
  exact RD.pack (blindAuction_block_84_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 84. -/
theorem blindAuction_block_84_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (3581664889 : U256) x0) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 84 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 95 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 0) rfl).drop 42 84 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (3581664889 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (489 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_84_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (3581664889 : U256) x0) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 84 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 95 (x0 :: R) mem rdata st C' := by
  exact RD.pack (blindAuction_block_84_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 95. -/
theorem blindAuction_block_95 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 95 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 0) rfl).drop 47 95 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Automatically generated RD summary for bytecode block at pc 98. -/
theorem blindAuction_block_98_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (21584924 : U256) x0) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 98 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 158 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 98) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push4 (21584924 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 5 rfl
  have r4 := r3.eq d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (158 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 158) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_98_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (21584924 : U256) x0) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 98 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 158 (x0 :: R) mem rdata st C' := by
  exact RD.pack (blindAuction_block_98_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 98. -/
theorem blindAuction_block_98_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (21584924 : U256) x0) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 98 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 110 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 98) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push4 (21584924 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 5 rfl
  have r4 := r3.eq d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (158 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_98_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (21584924 : U256) x0) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 98 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 110 (x0 :: R) mem rdata st C' := by
  exact RD.pack (blindAuction_block_98_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 110. -/
theorem blindAuction_block_110_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (318402539 : U256) x0) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 110 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 215 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 98) rfl).drop 6 110 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (318402539 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (215 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 215) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_110_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (318402539 : U256) x0) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 110 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 215 (x0 :: R) mem rdata st C' := by
  exact RD.pack (blindAuction_block_110_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 110. -/
theorem blindAuction_block_110_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (318402539 : U256) x0) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 110 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 121 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 98) rfl).drop 6 110 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (318402539 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (215 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_110_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (318402539 : U256) x0) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 110 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 121 (x0 :: R) mem rdata st C' := by
  exact RD.pack (blindAuction_block_110_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 121. -/
theorem blindAuction_block_121_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (707064940 : U256) x0) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 121 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 256 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 98) rfl).drop 11 121 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (707064940 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (256 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 256) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_121_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (707064940 : U256) x0) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 121 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 256 (x0 :: R) mem rdata st C' := by
  exact RD.pack (blindAuction_block_121_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 121. -/
theorem blindAuction_block_121_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (707064940 : U256) x0) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 121 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 132 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 98) rfl).drop 11 121 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (707064940 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (256 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_121_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (707064940 : U256) x0) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 121 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 132 (x0 :: R) mem rdata st C' := by
  exact RD.pack (blindAuction_block_121_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 132. -/
theorem blindAuction_block_132_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (951009005 : U256) x0) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 132 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 278 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 98) rfl).drop 16 132 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (951009005 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (278 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 278) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_132_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (951009005 : U256) x0) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 132 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 278 (x0 :: R) mem rdata st C' := by
  exact RD.pack (blindAuction_block_132_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 132. -/
theorem blindAuction_block_132_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (951009005 : U256) x0) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 132 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 143 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 98) rfl).drop 16 132 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (951009005 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (278 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_132_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (951009005 : U256) x0) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 132 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 143 (x0 :: R) mem rdata st C' := by
  exact RD.pack (blindAuction_block_132_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 143. -/
theorem blindAuction_block_143_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1020253707 : U256) x0) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 143 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 332 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 98) rfl).drop 21 143 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (1020253707 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (332 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 332) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_143_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1020253707 : U256) x0) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 143 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 332 (x0 :: R) mem rdata st C' := by
  exact RD.pack (blindAuction_block_143_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 143. -/
theorem blindAuction_block_143_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1020253707 : U256) x0) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 143 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 154 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 98) rfl).drop 21 143 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (1020253707 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (332 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_143_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1020253707 : U256) x0) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 143 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 154 (x0 :: R) mem rdata st C' := by
  exact RD.pack (blindAuction_block_143_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 154. -/
theorem blindAuction_block_154 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 154 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 154) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head

/-- Final stack for bytecode block summary `blindAuction_block_158_taken`. -/
abbrev blindAuction_block_158_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 158. -/
theorem blindAuction_block_158_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 158 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 169 (blindAuction_block_158_taken_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 158) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (169 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 169) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_158_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 158 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 169 (blindAuction_block_158_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_158_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_158_fallthrough`. -/
abbrev blindAuction_block_158_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 158. -/
theorem blindAuction_block_158_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 158 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 166 (blindAuction_block_158_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 158) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (169 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_158_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 158 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 166 (blindAuction_block_158_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_158_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 166. -/
theorem blindAuction_block_166 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 166 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 158) rfl).drop 6 166 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `blindAuction_block_169`. -/
abbrev blindAuction_block_169_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((4 : U256) :: (BitVec.ofNat 256 msg.data.size) :: (184 : U256) :: (189 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 169. -/
theorem blindAuction_block_169 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 169 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1660 (blindAuction_block_169_stack (msg := msg) (R := R)) mem rdata st (C + (25)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 169) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (189 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.push2 (184 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.calldatasize d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (4 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.push2 (1660 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1660) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_169_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 169 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1660 (blindAuction_block_169_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_169 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 184. -/
theorem blindAuction_block_184 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 184 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 510 R mem rdata st (C + (12)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 184) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (510 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 510) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_184_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 184 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 510 R mem rdata st C' := by
  exact RD.pack (blindAuction_block_184 hF hstack h)

/-- Final stack for bytecode block summary `blindAuction_block_189`. -/
abbrev blindAuction_block_189_stack {R : List U256} {m193 : U256} : List U256 :=
  (((64 : U256) + m193) :: R)

/-- Final memory for bytecode block summary `blindAuction_block_189`. -/
abbrev blindAuction_block_189_memory {mem : ByteArray} {x0 : U256} {x1 : U256} {m193 : U256} : ByteArray :=
  (writeWord (writeWord mem m193 x1) (m193 + (32 : U256)) x0)

/-- Automatically generated RD summary for bytecode block at pc 189. -/
theorem blindAuction_block_189 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {m193 : U256}
    (hstack : R.length + 5 ≤ 1024)
    (hm193 : Holds mem 64 (wordBytes m193))
    (h : RD fork blindAuctionBytecode msg g e0 189 (x0 :: x1 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 206 (blindAuction_block_189_stack (R := R) (m193 := m193)) (blindAuction_block_189_memory (mem := mem) (x0 := x0) (x1 := x1) (m193 := m193)) rdata st (C + (43 + growCost mem [(m193, 32)] + growCost (writeWord mem m193 x1) [((m193 + (32 : U256)), 32)])) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 189) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.mloadHolds d3.head hm193
  have d4 := d3.next 1 rfl
  have r5 := r4.swap3 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup4 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (32 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup4 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.swap2 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.swap1 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.swap2 d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.mstoreW d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.add d14.head
  exact RD.normalizeCounters r15 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_189_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {m193 : U256}
    (hstack : R.length + 5 ≤ 1024)
    (hm193 : Holds mem 64 (wordBytes m193))
    (h : RD fork blindAuctionBytecode msg g e0 189 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 206 (blindAuction_block_189_stack (R := R) (m193 := m193)) (blindAuction_block_189_memory (mem := mem) (x0 := x0) (x1 := x1) (m193 := m193)) rdata st C' := by
  exact RD.pack (blindAuction_block_189 hF hstack hm193 h)

/-- Automatically generated RD summary for bytecode block at pc 206. -/
theorem blindAuction_block_206 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m209 : U256} {out : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hm209 : Holds mem 64 (wordBytes m209))
    (hret : Holds mem m209.toNat out)
    (hretsize : out.size = (x0 - m209).toNat)
    (h : RD fork blindAuctionBytecode msg g e0 206 (x0 :: R) mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 206) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm209
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap2 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head
  have d7 := d6.next 1 rfl
  exact r7.retHolds d7.head hret hretsize

/-- Final stack for bytecode block summary `blindAuction_block_215_taken`. -/
abbrev blindAuction_block_215_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 215. -/
theorem blindAuction_block_215_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 215 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 226 (blindAuction_block_215_taken_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 215) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (226 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 226) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_215_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 215 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 226 (blindAuction_block_215_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_215_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_215_fallthrough`. -/
abbrev blindAuction_block_215_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 215. -/
theorem blindAuction_block_215_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 215 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 223 (blindAuction_block_215_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 215) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (226 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_215_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 215 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 223 (blindAuction_block_215_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_215_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 223. -/
theorem blindAuction_block_223 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 223 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 215) rfl).drop 6 223 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `blindAuction_block_226`. -/
abbrev blindAuction_block_226_stack {msg : Message fork} {st : TransactionState} {R : List U256} : List U256 :=
  ((bitwiseAnd (255 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (3 : U256)))) :: (240 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 226. -/
theorem blindAuction_block_226 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 226 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 240 (blindAuction_block_226_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 226) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (3 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  obtain ⟨C1, hC1, r4⟩ := r3.sload d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (240 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (255 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.and d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.dup2 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.jump d9.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 240) rfl rfl)
  exact ⟨_, by omega, r10⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_226_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 226 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 240 (blindAuction_block_226_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_226 hF hstack h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_240`. -/
abbrev blindAuction_block_240_stack {R : List U256} {m243 : U256} : List U256 :=
  (((32 : U256) + m243) :: R)

/-- Final memory for bytecode block summary `blindAuction_block_240`. -/
abbrev blindAuction_block_240_memory {mem : ByteArray} {x0 : U256} {m243 : U256} : ByteArray :=
  (writeWord mem m243 (isZero (isZero x0)))

/-- Automatically generated RD summary for bytecode block at pc 240. -/
theorem blindAuction_block_240 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m243 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm243 : Holds mem 64 (wordBytes m243))
    (h : RD fork blindAuctionBytecode msg g e0 240 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 206 (blindAuction_block_240_stack (R := R) (m243 := m243)) (blindAuction_block_240_memory (mem := mem) (x0 := x0) (m243 := m243)) rdata st (C + (39 + growCost mem [(m243, 32)])) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 240) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm243
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.dup2 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.mstoreW d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (32 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.add d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (206 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jump d11.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 206) rfl rfl)
  exact RD.normalizeCounters r12 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_240_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m243 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm243 : Holds mem 64 (wordBytes m243))
    (h : RD fork blindAuctionBytecode msg g e0 240 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 206 (blindAuction_block_240_stack (R := R) (m243 := m243)) (blindAuction_block_240_memory (mem := mem) (x0 := x0) (m243 := m243)) rdata st C' := by
  exact RD.pack (blindAuction_block_240 hF hstack hm243 h)

/-- Final stack for bytecode block summary `blindAuction_block_256_taken`. -/
abbrev blindAuction_block_256_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 256. -/
theorem blindAuction_block_256_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 256 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 267 (blindAuction_block_256_taken_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 256) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (267 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 267) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_256_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 256 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 267 (blindAuction_block_256_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_256_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_256_fallthrough`. -/
abbrev blindAuction_block_256_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 256. -/
theorem blindAuction_block_256_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 256 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 264 (blindAuction_block_256_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 256) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (267 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_256_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 256 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 264 (blindAuction_block_256_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_256_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 264. -/
theorem blindAuction_block_264 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 264 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 256) rfl).drop 6 264 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `blindAuction_block_267`. -/
abbrev blindAuction_block_267_stack {R : List U256} : List U256 :=
  ((276 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 267. -/
theorem blindAuction_block_267 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 267 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 566 (blindAuction_block_267_stack (R := R)) mem rdata st (C + (17)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 267) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (276 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.push2 (566 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 566) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_267_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 267 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 566 (blindAuction_block_267_stack (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_267 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 276. -/
theorem blindAuction_block_276 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork blindAuctionBytecode msg g e0 276 R mem rdata st C)
    : RDret fork msg e0 st .empty := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 276) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  exact r1.stop d1.head

/-- Final stack for bytecode block summary `blindAuction_block_278_taken`. -/
abbrev blindAuction_block_278_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 278. -/
theorem blindAuction_block_278_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 278 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 289 (blindAuction_block_278_taken_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 278) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (289 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 289) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_278_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 278 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 289 (blindAuction_block_278_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_278_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_278_fallthrough`. -/
abbrev blindAuction_block_278_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 278. -/
theorem blindAuction_block_278_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 278 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 286 (blindAuction_block_278_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 278) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (289 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_278_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 278 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 286 (blindAuction_block_278_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_278_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 286. -/
theorem blindAuction_block_286 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 286 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 278) rfl).drop 6 286 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `blindAuction_block_289`. -/
abbrev blindAuction_block_289_stack {msg : Message fork} {st : TransactionState} {R : List U256} : List U256 :=
  ((bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (0 : U256)))) :: (308 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 289. -/
theorem blindAuction_block_289 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 289 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 308 (blindAuction_block_289_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 289) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨C1, hC1, r4⟩ := r3.sload d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (308 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (1 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (1 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push1 (160 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.shl d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.sub d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.and d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.dup2 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.jump d13.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 308) rfl rfl)
  exact ⟨_, by omega, r14⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_289_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 289 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 308 (blindAuction_block_289_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_289 hF hstack h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_308`. -/
abbrev blindAuction_block_308_stack {R : List U256} {m311 : U256} : List U256 :=
  (((32 : U256) + m311) :: R)

/-- Final memory for bytecode block summary `blindAuction_block_308`. -/
abbrev blindAuction_block_308_memory {mem : ByteArray} {x0 : U256} {m311 : U256} : ByteArray :=
  (writeWord mem m311 (bitwiseAnd x0 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))))

/-- Automatically generated RD summary for bytecode block at pc 308. -/
theorem blindAuction_block_308 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m311 : U256}
    (hstack : R.length + 5 ≤ 1024)
    (hm311 : Holds mem 64 (wordBytes m311))
    (h : RD fork blindAuctionBytecode msg g e0 308 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 206 (blindAuction_block_308_stack (R := R) (m311 := m311)) (blindAuction_block_308_memory (mem := mem) (x0 := x0) (m311 := m311)) rdata st (C + (54 + growCost mem [(m311, 32)])) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 308) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm311
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (1 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push1 (1 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (160 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shl d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.sub d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.swap2 d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.and d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.dup2 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.mstoreW d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (32 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.add d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (206 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jump d16.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 206) rfl rfl)
  exact RD.normalizeCounters r17 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_308_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m311 : U256}
    (hstack : R.length + 5 ≤ 1024)
    (hm311 : Holds mem 64 (wordBytes m311))
    (h : RD fork blindAuctionBytecode msg g e0 308 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 206 (blindAuction_block_308_stack (R := R) (m311 := m311)) (blindAuction_block_308_memory (mem := mem) (x0 := x0) (m311 := m311)) rdata st C' := by
  exact RD.pack (blindAuction_block_308 hF hstack hm311 h)

/-- Final stack for bytecode block summary `blindAuction_block_332_taken`. -/
abbrev blindAuction_block_332_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 332. -/
theorem blindAuction_block_332_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 332 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 343 (blindAuction_block_332_taken_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 332) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (343 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 343) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_332_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 332 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 343 (blindAuction_block_332_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_332_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_332_fallthrough`. -/
abbrev blindAuction_block_332_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 332. -/
theorem blindAuction_block_332_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 332 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 340 (blindAuction_block_332_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 332) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (343 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_332_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 332 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 340 (blindAuction_block_332_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_332_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 340. -/
theorem blindAuction_block_340 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 340 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 332) rfl).drop 6 340 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `blindAuction_block_343`. -/
abbrev blindAuction_block_343_stack {R : List U256} : List U256 :=
  ((276 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 343. -/
theorem blindAuction_block_343 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 343 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 834 (blindAuction_block_343_stack (R := R)) mem rdata st (C + (17)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 343) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (276 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.push2 (834 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 834) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_343_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 343 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 834 (blindAuction_block_343_stack (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_343 hF hstack h)

/-- Final stack for bytecode block summary `blindAuction_block_352_taken`. -/
abbrev blindAuction_block_352_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 352. -/
theorem blindAuction_block_352_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 352 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 363 (blindAuction_block_352_taken_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 352) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (363 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 363) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_352_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 352 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 363 (blindAuction_block_352_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_352_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_352_fallthrough`. -/
abbrev blindAuction_block_352_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 352. -/
theorem blindAuction_block_352_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 352 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 360 (blindAuction_block_352_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 352) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (363 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_352_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 352 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 360 (blindAuction_block_352_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_352_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 360. -/
theorem blindAuction_block_360 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 360 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 352) rfl).drop 6 360 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `blindAuction_block_363`. -/
abbrev blindAuction_block_363_stack {msg : Message fork} {st : TransactionState} {R : List U256} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (1 : U256))) :: (373 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 363. -/
theorem blindAuction_block_363 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 363 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 373 (blindAuction_block_363_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 363) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (373 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.push1 (1 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  obtain ⟨C1, hC1, r5⟩ := r4.sload d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.jump d6.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 373) rfl rfl)
  exact ⟨_, by omega, r7⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_363_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 363 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 373 (blindAuction_block_363_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_363 hF hstack h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_373`. -/
abbrev blindAuction_block_373_stack {R : List U256} {m376 : U256} : List U256 :=
  (((32 : U256) + m376) :: R)

/-- Final memory for bytecode block summary `blindAuction_block_373`. -/
abbrev blindAuction_block_373_memory {mem : ByteArray} {x0 : U256} {m376 : U256} : ByteArray :=
  (writeWord mem m376 x0)

/-- Automatically generated RD summary for bytecode block at pc 373. -/
theorem blindAuction_block_373 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m376 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm376 : Holds mem 64 (wordBytes m376))
    (h : RD fork blindAuctionBytecode msg g e0 373 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 206 (blindAuction_block_373_stack (R := R) (m376 := m376)) (blindAuction_block_373_memory (mem := mem) (x0 := x0) (m376 := m376)) rdata st (C + (33 + growCost mem [(m376, 32)])) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 373) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm376
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.mstoreW d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (32 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.add d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (206 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jump d9.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 206) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_373_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m376 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm376 : Holds mem 64 (wordBytes m376))
    (h : RD fork blindAuctionBytecode msg g e0 373 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 206 (blindAuction_block_373_stack (R := R) (m376 := m376)) (blindAuction_block_373_memory (mem := mem) (x0 := x0) (m376 := m376)) rdata st C' := by
  exact RD.pack (blindAuction_block_373 hF hstack hm376 h)

/-- Final stack for bytecode block summary `blindAuction_block_387_taken`. -/
abbrev blindAuction_block_387_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 387. -/
theorem blindAuction_block_387_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 387 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 398 (blindAuction_block_387_taken_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 387) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (398 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 398) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_387_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 387 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 398 (blindAuction_block_387_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_387_taken hF hstack hcond h)

end BlindAuction.RuntimeBlocks
