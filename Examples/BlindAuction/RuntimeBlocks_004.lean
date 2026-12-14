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

/-- Final stack for bytecode block summary `blindAuction_block_1699`. -/
abbrev blindAuction_block_1699_stack {msg : Message fork} {x0 : U256} {x3 : U256} {R : List U256} : List U256 :=
  ((loadWord msg.data ((32 : U256) + x3).toNat 32) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1699. -/
theorem blindAuction_block_1699 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations blindAuctionBytecode) x5.toNat = true)
    (h : RD fork blindAuctionBytecode msg g e0 1699 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 x5.toNat (blindAuction_block_1699_stack (msg := msg) (x0 := x0) (x3 := x3) (R := R)) mem rdata st (C + (39)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1699) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap5 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (32 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.swap4 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap4 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.calldataload d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.swap4 d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.pop d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.pop d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.pop d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.jump d12.head hvalid
  exact RD.normalizeCounters r13 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1699_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations blindAuctionBytecode) x5.toNat = true)
    (h : RD fork blindAuctionBytecode msg g e0 1699 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 x5.toNat (blindAuction_block_1699_stack (msg := msg) (x0 := x0) (x3 := x3) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1699 hF hstack hvalid h)

/-- Final stack for bytecode block summary `blindAuction_block_1713_taken`. -/
abbrev blindAuction_block_1713_taken_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: (0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1713. -/
theorem blindAuction_block_1713_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (signedLessThan (x0 + (31 : U256)) x1) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1713 (x0 :: x1 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1729 (blindAuction_block_1713_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1713) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup4 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (31 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.dup5 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.slt d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (1729 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiT d9.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1729) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1713_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (signedLessThan (x0 + (31 : U256)) x1) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1713 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1729 (blindAuction_block_1713_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1713_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_1713_fallthrough`. -/
abbrev blindAuction_block_1713_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: (0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1713. -/
theorem blindAuction_block_1713_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (signedLessThan (x0 + (31 : U256)) x1) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1713 (x0 :: x1 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1726 (blindAuction_block_1713_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1713) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup4 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (31 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.dup5 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.slt d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (1729 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiNT d9.head hcond
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1713_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (signedLessThan (x0 + (31 : U256)) x1) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1713 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1726 (blindAuction_block_1713_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1713_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 1726. -/
theorem blindAuction_block_1726 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1726 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1713) rfl).drop 10 1726 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `blindAuction_block_1729_taken`. -/
abbrev blindAuction_block_1729_taken_stack {msg : Message fork} {x1 : U256} {x2 : U256} {R : List U256} : List U256 :=
  ((loadWord msg.data x2.toNat 32) :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1729. -/
theorem blindAuction_block_1729_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan (loadWord msg.data x2.toNat 32) (0xffffffffffffffff : U256))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1729 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1752 (blindAuction_block_1729_taken_stack (msg := msg) (x1 := x1) (x2 := x2) (R := R)) mem rdata st (C + (34)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1729) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.calldataload d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push8 (0xffffffffffffffff : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 9 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.gt d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.iszero d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (1752 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiT d9.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1752) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1729_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan (loadWord msg.data x2.toNat 32) (0xffffffffffffffff : U256))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1729 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1752 (blindAuction_block_1729_taken_stack (msg := msg) (x1 := x1) (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1729_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_1729_fallthrough`. -/
abbrev blindAuction_block_1729_fallthrough_stack {msg : Message fork} {x1 : U256} {x2 : U256} {R : List U256} : List U256 :=
  ((loadWord msg.data x2.toNat 32) :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1729. -/
theorem blindAuction_block_1729_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan (loadWord msg.data x2.toNat 32) (0xffffffffffffffff : U256))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1729 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1749 (blindAuction_block_1729_fallthrough_stack (msg := msg) (x1 := x1) (x2 := x2) (R := R)) mem rdata st (C + (34)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1729) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.calldataload d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push8 (0xffffffffffffffff : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 9 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.gt d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.iszero d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (1752 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiNT d9.head hcond
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1729_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan (loadWord msg.data x2.toNat 32) (0xffffffffffffffff : U256))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1729 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1749 (blindAuction_block_1729_fallthrough_stack (msg := msg) (x1 := x1) (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1729_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 1749. -/
theorem blindAuction_block_1749 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1749 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1729) rfl).drop 10 1749 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `blindAuction_block_1752_taken`. -/
abbrev blindAuction_block_1752_taken_stack {x0 : U256} {x2 : U256} {x3 : U256} {R : List U256} : List U256 :=
  (x0 :: (x2 + (32 : U256)) :: x2 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1752. -/
theorem blindAuction_block_1752_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (isZero (greaterThan ((x2 + (bitwiseShl (5 : U256) x0)) + (32 : U256)) x3)) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1752 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1778 (blindAuction_block_1752_taken_stack (x0 := x0) (x2 := x2) (x3 := x3) (R := R)) mem rdata st (C + (58)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1752) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (32 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup4 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.swap2 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.dup4 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (32 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup3 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (5 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.shl d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.dup6 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.add d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.add d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.gt d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.iszero d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.push2 (1778 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 3 rfl
  have r18 := r17.jumpiT d17.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1778) rfl rfl)
  exact RD.normalizeCounters r18 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1752_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (isZero (greaterThan ((x2 + (bitwiseShl (5 : U256) x0)) + (32 : U256)) x3)) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1752 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1778 (blindAuction_block_1752_taken_stack (x0 := x0) (x2 := x2) (x3 := x3) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1752_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_1752_fallthrough`. -/
abbrev blindAuction_block_1752_fallthrough_stack {x0 : U256} {x2 : U256} {x3 : U256} {R : List U256} : List U256 :=
  (x0 :: (x2 + (32 : U256)) :: x2 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1752. -/
theorem blindAuction_block_1752_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (isZero (greaterThan ((x2 + (bitwiseShl (5 : U256) x0)) + (32 : U256)) x3)) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1752 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1775 (blindAuction_block_1752_fallthrough_stack (x0 := x0) (x2 := x2) (x3 := x3) (R := R)) mem rdata st (C + (58)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1752) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (32 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup4 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.swap2 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.dup4 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (32 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup3 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (5 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.shl d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.dup6 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.add d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.add d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.gt d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.iszero d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.push2 (1778 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 3 rfl
  have r18 := r17.jumpiNT d17.head hcond
  exact RD.normalizeCounters r18 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1752_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (isZero (greaterThan ((x2 + (bitwiseShl (5 : U256) x0)) + (32 : U256)) x3)) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1752 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1775 (blindAuction_block_1752_fallthrough_stack (x0 := x0) (x2 := x2) (x3 := x3) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1752_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 1775. -/
theorem blindAuction_block_1775 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1775 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1752) rfl).drop 18 1775 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `blindAuction_block_1778`. -/
abbrev blindAuction_block_1778_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  (x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1778. -/
theorem blindAuction_block_1778 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations blindAuctionBytecode) x4.toNat = true)
    (h : RD fork blindAuctionBytecode msg g e0 1778 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 x4.toNat (blindAuction_block_1778_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1778) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap3 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.swap3 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.jump d6.head hvalid
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1778_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations blindAuctionBytecode) x4.toNat = true)
    (h : RD fork blindAuctionBytecode msg g e0 1778 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 x4.toNat (blindAuction_block_1778_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1778 hF hvalid h)

/-- Final stack for bytecode block summary `blindAuction_block_1785_taken`. -/
abbrev blindAuction_block_1785_taken_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: (0 : U256) :: (0 : U256) :: (0 : U256) :: (0 : U256) :: (0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1785. -/
theorem blindAuction_block_1785_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 11 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (96 : U256))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1785 (x0 :: x1 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1806 (blindAuction_block_1785_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (44)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1785) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push0 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (96 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup8 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup10 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.sub d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.slt d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.iszero d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (1806 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.jumpiT d14.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1806) rfl rfl)
  exact RD.normalizeCounters r15 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1785_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 11 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (96 : U256))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1785 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1806 (blindAuction_block_1785_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1785_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_1785_fallthrough`. -/
abbrev blindAuction_block_1785_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: (0 : U256) :: (0 : U256) :: (0 : U256) :: (0 : U256) :: (0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1785. -/
theorem blindAuction_block_1785_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 11 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (96 : U256))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1785 (x0 :: x1 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1803 (blindAuction_block_1785_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (44)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1785) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push0 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (96 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup8 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup10 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.sub d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.slt d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.iszero d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (1806 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.jumpiNT d14.head hcond
  exact RD.normalizeCounters r15 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1785_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 11 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (96 : U256))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1785 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1803 (blindAuction_block_1785_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1785_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 1803. -/
theorem blindAuction_block_1803 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1803 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1785) rfl).drop 15 1803 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `blindAuction_block_1806_taken`. -/
abbrev blindAuction_block_1806_taken_stack {msg : Message fork} {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {x5 : U256} {x6 : U256} {R : List U256} : List U256 :=
  ((loadWord msg.data x6.toNat 32) :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1806. -/
theorem blindAuction_block_1806_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (isZero (greaterThan (loadWord msg.data x6.toNat 32) (0xffffffffffffffff : U256))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1806 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1828 (blindAuction_block_1806_taken_stack (msg := msg) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) mem rdata st (C + (32)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1806) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup7 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.calldataload d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push8 (0xffffffffffffffff : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 9 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.gt d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.iszero d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (1828 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1828) rfl rfl)
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1806_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (isZero (greaterThan (loadWord msg.data x6.toNat 32) (0xffffffffffffffff : U256))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1806 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1828 (blindAuction_block_1806_taken_stack (msg := msg) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1806_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_1806_fallthrough`. -/
abbrev blindAuction_block_1806_fallthrough_stack {msg : Message fork} {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {x5 : U256} {x6 : U256} {R : List U256} : List U256 :=
  ((loadWord msg.data x6.toNat 32) :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1806. -/
theorem blindAuction_block_1806_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (isZero (greaterThan (loadWord msg.data x6.toNat 32) (0xffffffffffffffff : U256))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1806 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1825 (blindAuction_block_1806_fallthrough_stack (msg := msg) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) mem rdata st (C + (32)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1806) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup7 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.calldataload d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push8 (0xffffffffffffffff : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 9 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.gt d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.iszero d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (1828 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1806_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (isZero (greaterThan (loadWord msg.data x6.toNat 32) (0xffffffffffffffff : U256))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1806 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1825 (blindAuction_block_1806_fallthrough_stack (msg := msg) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1806_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 1825. -/
theorem blindAuction_block_1825 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1825 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1806) rfl).drop 9 1825 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `blindAuction_block_1828`. -/
abbrev blindAuction_block_1828_stack {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {x5 : U256} {x6 : U256} {x7 : U256} {x8 : U256} {R : List U256} : List U256 :=
  ((x7 + x0) :: x8 :: (1840 : U256) :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1828. -/
theorem blindAuction_block_1828 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : U256} {R : List U256}
    (hstack : R.length + 13 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1828 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1713 (blindAuction_block_1828_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) mem rdata st (C + (27)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1828) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (1840 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup10 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup11 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (1713 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1713) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1828_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : U256} {R : List U256}
    (hstack : R.length + 13 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1828 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1713 (blindAuction_block_1828_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1828 hF hstack h)

/-- Final stack for bytecode block summary `blindAuction_block_1840_taken`. -/
abbrev blindAuction_block_1840_taken_stack {msg : Message fork} {x0 : U256} {x1 : U256} {x3 : U256} {x4 : U256} {x5 : U256} {x6 : U256} {x9 : U256} {R : List U256} : List U256 :=
  ((loadWord msg.data (x9 + (32 : U256)).toNat 32) :: x3 :: x4 :: x5 :: x6 :: x0 :: x1 :: x9 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1840. -/
theorem blindAuction_block_1840_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (isZero (greaterThan (loadWord msg.data (x9 + (32 : U256)).toNat 32) (0xffffffffffffffff : U256))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1840 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1871 (blindAuction_block_1840_taken_stack (msg := msg) (x0 := x0) (x1 := x1) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x9 := x9) (R := R)) mem rdata st (C + (53)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1840) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.swap8 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.swap6 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (32 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup8 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push8 (0xffffffffffffffff : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 9 rfl
  have r13 := r12.dup2 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.gt d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.iszero d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (1871 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jumpiT d16.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1871) rfl rfl)
  exact RD.normalizeCounters r17 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1840_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (isZero (greaterThan (loadWord msg.data (x9 + (32 : U256)).toNat 32) (0xffffffffffffffff : U256))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1840 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1871 (blindAuction_block_1840_taken_stack (msg := msg) (x0 := x0) (x1 := x1) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x9 := x9) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1840_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_1840_fallthrough`. -/
abbrev blindAuction_block_1840_fallthrough_stack {msg : Message fork} {x0 : U256} {x1 : U256} {x3 : U256} {x4 : U256} {x5 : U256} {x6 : U256} {x9 : U256} {R : List U256} : List U256 :=
  ((loadWord msg.data (x9 + (32 : U256)).toNat 32) :: x3 :: x4 :: x5 :: x6 :: x0 :: x1 :: x9 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1840. -/
theorem blindAuction_block_1840_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (isZero (greaterThan (loadWord msg.data (x9 + (32 : U256)).toNat 32) (0xffffffffffffffff : U256))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1840 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1868 (blindAuction_block_1840_fallthrough_stack (msg := msg) (x0 := x0) (x1 := x1) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x9 := x9) (R := R)) mem rdata st (C + (53)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1840) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.swap8 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.swap6 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (32 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup8 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push8 (0xffffffffffffffff : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 9 rfl
  have r13 := r12.dup2 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.gt d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.iszero d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (1871 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jumpiNT d16.head hcond
  exact RD.normalizeCounters r17 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1840_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (isZero (greaterThan (loadWord msg.data (x9 + (32 : U256)).toNat 32) (0xffffffffffffffff : U256))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1840 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1868 (blindAuction_block_1840_fallthrough_stack (msg := msg) (x0 := x0) (x1 := x1) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x9 := x9) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1840_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 1868. -/
theorem blindAuction_block_1868 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1868 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1840) rfl).drop 17 1868 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `blindAuction_block_1871`. -/
abbrev blindAuction_block_1871_stack {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {x5 : U256} {x6 : U256} {x7 : U256} {x8 : U256} {R : List U256} : List U256 :=
  ((x7 + x0) :: x8 :: (1883 : U256) :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1871. -/
theorem blindAuction_block_1871 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : U256} {R : List U256}
    (hstack : R.length + 13 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1871 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1713 (blindAuction_block_1871_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) mem rdata st (C + (27)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1871) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (1883 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup10 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup11 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (1713 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1713) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1871_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : U256} {R : List U256}
    (hstack : R.length + 13 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1871 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1713 (blindAuction_block_1871_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1871 hF hstack h)

/-- Final stack for bytecode block summary `blindAuction_block_1883_taken`. -/
abbrev blindAuction_block_1883_taken_stack {msg : Message fork} {x0 : U256} {x1 : U256} {x3 : U256} {x4 : U256} {x7 : U256} {x8 : U256} {x9 : U256} {R : List U256} : List U256 :=
  ((loadWord msg.data (x9 + (64 : U256)).toNat 32) :: x3 :: x4 :: x0 :: x1 :: x7 :: x8 :: x9 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1883. -/
theorem blindAuction_block_1883_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (isZero (greaterThan (loadWord msg.data (x9 + (64 : U256)).toNat 32) (0xffffffffffffffff : U256))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1883 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1914 (blindAuction_block_1883_taken_stack (msg := msg) (x0 := x0) (x1 := x1) (x3 := x3) (x4 := x4) (x7 := x7) (x8 := x8) (x9 := x9) (R := R)) mem rdata st (C + (53)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1883) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.swap6 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.swap4 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (64 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup8 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push8 (0xffffffffffffffff : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 9 rfl
  have r13 := r12.dup2 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.gt d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.iszero d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (1914 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jumpiT d16.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1914) rfl rfl)
  exact RD.normalizeCounters r17 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1883_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (isZero (greaterThan (loadWord msg.data (x9 + (64 : U256)).toNat 32) (0xffffffffffffffff : U256))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1883 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1914 (blindAuction_block_1883_taken_stack (msg := msg) (x0 := x0) (x1 := x1) (x3 := x3) (x4 := x4) (x7 := x7) (x8 := x8) (x9 := x9) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1883_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_1883_fallthrough`. -/
abbrev blindAuction_block_1883_fallthrough_stack {msg : Message fork} {x0 : U256} {x1 : U256} {x3 : U256} {x4 : U256} {x7 : U256} {x8 : U256} {x9 : U256} {R : List U256} : List U256 :=
  ((loadWord msg.data (x9 + (64 : U256)).toNat 32) :: x3 :: x4 :: x0 :: x1 :: x7 :: x8 :: x9 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1883. -/
theorem blindAuction_block_1883_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (isZero (greaterThan (loadWord msg.data (x9 + (64 : U256)).toNat 32) (0xffffffffffffffff : U256))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1883 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1911 (blindAuction_block_1883_fallthrough_stack (msg := msg) (x0 := x0) (x1 := x1) (x3 := x3) (x4 := x4) (x7 := x7) (x8 := x8) (x9 := x9) (R := R)) mem rdata st (C + (53)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1883) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.swap6 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.swap4 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (64 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup8 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push8 (0xffffffffffffffff : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 9 rfl
  have r13 := r12.dup2 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.gt d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.iszero d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (1914 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jumpiNT d16.head hcond
  exact RD.normalizeCounters r17 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1883_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (isZero (greaterThan (loadWord msg.data (x9 + (64 : U256)).toNat 32) (0xffffffffffffffff : U256))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1883 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1911 (blindAuction_block_1883_fallthrough_stack (msg := msg) (x0 := x0) (x1 := x1) (x3 := x3) (x4 := x4) (x7 := x7) (x8 := x8) (x9 := x9) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1883_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 1911. -/
theorem blindAuction_block_1911 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1911 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1883) rfl).drop 17 1911 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `blindAuction_block_1914`. -/
abbrev blindAuction_block_1914_stack {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {x5 : U256} {x6 : U256} {x7 : U256} {x8 : U256} {R : List U256} : List U256 :=
  ((x7 + x0) :: x8 :: (1926 : U256) :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1914. -/
theorem blindAuction_block_1914 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : U256} {R : List U256}
    (hstack : R.length + 13 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1914 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1713 (blindAuction_block_1914_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) mem rdata st (C + (27)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1914) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (1926 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup10 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup11 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (1713 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1713) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1914_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : U256} {R : List U256}
    (hstack : R.length + 13 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1914 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1713 (blindAuction_block_1914_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1914 hF hstack h)

/-- Final stack for bytecode block summary `blindAuction_block_1926`. -/
abbrev blindAuction_block_1926_stack {x0 : U256} {x1 : U256} {x5 : U256} {x6 : U256} {x7 : U256} {x8 : U256} {R : List U256} : List U256 :=
  (x0 :: x1 :: x5 :: x6 :: x7 :: x8 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1926. -/
theorem blindAuction_block_1926 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations blindAuctionBytecode) x11.toNat = true)
    (h : RD fork blindAuctionBytecode msg g e0 1926 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 x11.toNat (blindAuction_block_1926_stack (x0 := x0) (x1 := x1) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) mem rdata st (C + (52)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1926) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap8 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.swap11 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.swap7 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.swap10 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.swap5 d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.swap8 d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.pop d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.swap3 d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.swap6 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.swap4 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.swap5 d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.swap3 d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.pop d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.pop d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.pop d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.jump d17.head hvalid
  exact RD.normalizeCounters r18 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1926_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations blindAuctionBytecode) x11.toNat = true)
    (h : RD fork blindAuctionBytecode msg g e0 1926 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 x11.toNat (blindAuction_block_1926_stack (x0 := x0) (x1 := x1) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1926 hF hvalid h)

/-- Final stack for bytecode block summary `blindAuction_block_1944_taken`. -/
abbrev blindAuction_block_1944_taken_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1944. -/
theorem blindAuction_block_1944_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1944 (x0 :: x1 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1960 (blindAuction_block_1944_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (34)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1944) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (32 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup5 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.slt d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.iszero d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (1960 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiT d9.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1960) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1944_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1944 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1960 (blindAuction_block_1944_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1944_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_1944_fallthrough`. -/
abbrev blindAuction_block_1944_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1944. -/
theorem blindAuction_block_1944_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1944 (x0 :: x1 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1957 (blindAuction_block_1944_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (34)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1944) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (32 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup5 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.slt d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.iszero d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (1960 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiNT d9.head hcond
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1944_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1944 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1957 (blindAuction_block_1944_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1944_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 1957. -/
theorem blindAuction_block_1957 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1957 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1944) rfl).drop 10 1957 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `blindAuction_block_1960`. -/
abbrev blindAuction_block_1960_stack {msg : Message fork} {x1 : U256} {R : List U256} : List U256 :=
  ((loadWord msg.data x1.toNat 32) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1960. -/
theorem blindAuction_block_1960 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations blindAuctionBytecode) x3.toNat = true)
    (h : RD fork blindAuctionBytecode msg g e0 1960 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 x3.toNat (blindAuction_block_1960_stack (msg := msg) (x1 := x1) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1960) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.calldataload d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.swap2 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.jump d6.head hvalid
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1960_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations blindAuctionBytecode) x3.toNat = true)
    (h : RD fork blindAuctionBytecode msg g e0 1960 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 x3.toNat (blindAuction_block_1960_stack (msg := msg) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1960 hF hvalid h)

/-- Automatically generated RD summary for bytecode block at pc 1967. -/
theorem blindAuction_block_1967 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1967 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1967) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (1313373041 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.push1 (224 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shl d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.mstoreW d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (50 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (4 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.mstoreW d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (36 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.push0 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  exact RD.genRev r11 d11.head

/-- Final stack for bytecode block summary `blindAuction_block_1987_taken`. -/
abbrev blindAuction_block_1987_taken_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1987. -/
theorem blindAuction_block_1987_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1987 (x0 :: x1 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 2003 (blindAuction_block_1987_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (34)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1987) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (32 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup5 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.slt d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.iszero d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (2003 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiT d9.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 2003) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1987_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1987 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 2003 (blindAuction_block_1987_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1987_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_1987_fallthrough`. -/
abbrev blindAuction_block_1987_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1987. -/
theorem blindAuction_block_1987_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1987 (x0 :: x1 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 2000 (blindAuction_block_1987_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (34)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1987) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (32 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup5 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.slt d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.iszero d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (2003 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiNT d9.head hcond
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1987_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1987 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 2000 (blindAuction_block_1987_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1987_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 2000. -/
theorem blindAuction_block_2000 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 2000 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1987) rfl).drop 10 2000 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `blindAuction_block_2003_taken`. -/
abbrev blindAuction_block_2003_taken_stack {msg : Message fork} {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((loadWord msg.data x1.toNat 32) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2003. -/
theorem blindAuction_block_2003_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (equal (loadWord msg.data x1.toNat 32) (isZero (isZero (loadWord msg.data x1.toNat 32)))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 2003 (x0 :: x1 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 2018 (blindAuction_block_2003_taken_stack (msg := msg) (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (35)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 2003) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.calldataload d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.dup2 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.eq d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (2018 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiT d9.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 2018) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_2003_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (equal (loadWord msg.data x1.toNat 32) (isZero (isZero (loadWord msg.data x1.toNat 32)))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 2003 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 2018 (blindAuction_block_2003_taken_stack (msg := msg) (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_2003_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_2003_fallthrough`. -/
abbrev blindAuction_block_2003_fallthrough_stack {msg : Message fork} {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((loadWord msg.data x1.toNat 32) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2003. -/
theorem blindAuction_block_2003_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (equal (loadWord msg.data x1.toNat 32) (isZero (isZero (loadWord msg.data x1.toNat 32)))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 2003 (x0 :: x1 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 2015 (blindAuction_block_2003_fallthrough_stack (msg := msg) (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (35)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 2003) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.calldataload d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.dup2 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.eq d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (2018 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiNT d9.head hcond
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_2003_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (equal (loadWord msg.data x1.toNat 32) (isZero (isZero (loadWord msg.data x1.toNat 32)))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 2003 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 2015 (blindAuction_block_2003_fallthrough_stack (msg := msg) (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_2003_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 2015. -/
theorem blindAuction_block_2015 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 2015 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 2003) rfl).drop 10 2015 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `blindAuction_block_2018`. -/
abbrev blindAuction_block_2018_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2018. -/
theorem blindAuction_block_2018 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations blindAuctionBytecode) x4.toNat = true)
    (h : RD fork blindAuctionBytecode msg g e0 2018 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 x4.toNat (blindAuction_block_2018_stack (x0 := x0) (R := R)) mem rdata st (C + (21)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 2018) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap4 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.swap3 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.jump d6.head hvalid
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_2018_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations blindAuctionBytecode) x4.toNat = true)
    (h : RD fork blindAuctionBytecode msg g e0 2018 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 x4.toNat (blindAuction_block_2018_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_2018 hF hvalid h)

/-- Automatically generated RD summary for bytecode block at pc 2025. -/
theorem blindAuction_block_2025 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 2025 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 2025) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (1313373041 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.push1 (224 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shl d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.mstoreW d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (17 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (4 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.mstoreW d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (36 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.push0 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  exact RD.genRev r11 d11.head

/-- Final stack for bytecode block summary `blindAuction_block_2045_taken`. -/
abbrev blindAuction_block_2045_taken_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((x1 + x0) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2045. -/
theorem blindAuction_block_2045_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan x0 (x1 + x0))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 2045 (x0 :: x1 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1654 (blindAuction_block_2045_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (35)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 2045) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup3 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.gt d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.iszero d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (1654 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiT d9.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1654) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_2045_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan x0 (x1 + x0))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 2045 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1654 (blindAuction_block_2045_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_2045_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_2045_fallthrough`. -/
abbrev blindAuction_block_2045_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((x1 + x0) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2045. -/
theorem blindAuction_block_2045_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan x0 (x1 + x0))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 2045 (x0 :: x1 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 2057 (blindAuction_block_2045_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (35)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 2045) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup3 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.gt d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.iszero d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (1654 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiNT d9.head hcond
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_2045_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan x0 (x1 + x0))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 2045 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 2057 (blindAuction_block_2045_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_2045_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_2057`. -/
abbrev blindAuction_block_2057_stack {R : List U256} : List U256 :=
  ((1654 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 2057. -/
theorem blindAuction_block_2057 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 2057 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 2025 (blindAuction_block_2057_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 2045) rfl).drop 10 2057 rfl
  have r1 := r0.push2 (1654 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (2025 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 2025) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_2057_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 2057 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 2025 (blindAuction_block_2057_stack (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_2057 hF hstack h)

/-- Final stack for bytecode block summary `blindAuction_block_2064_taken`. -/
abbrev blindAuction_block_2064_taken_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((x0 - x1) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2064. -/
theorem blindAuction_block_2064_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan (x0 - x1) x0)) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 2064 (x0 :: x1 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1654 (blindAuction_block_2064_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (35)) := by
  have r0 := h
  have r1 := r0.jumpdest (op_at hF)
  have r2 := r1.dup2 (op_at hF) (by rd_ov)
  have r3 := r2.dup2 (op_at hF) (by rd_ov)
  have r4 := r3.sub (op_at hF)
  have r5 := r4.dup2 (op_at hF) (by rd_ov)
  have r6 := r5.dup2 (op_at hF) (by rd_ov)
  have r7 := r6.gt (op_at hF)
  have r8 := r7.iszero (op_at hF)
  have r9 := r8.push2 (1654 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r10 := r9.jumpiT (op_at hF) hcond (by jump_dest)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_2064_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan (x0 - x1) x0)) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 2064 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1654 (blindAuction_block_2064_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_2064_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_2064_fallthrough`. -/
abbrev blindAuction_block_2064_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((x0 - x1) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2064. -/
theorem blindAuction_block_2064_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan (x0 - x1) x0)) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 2064 (x0 :: x1 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 2076 (blindAuction_block_2064_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (35)) := by
  have r0 := h
  have r1 := r0.jumpdest (op_at hF)
  have r2 := r1.dup2 (op_at hF) (by rd_ov)
  have r3 := r2.dup2 (op_at hF) (by rd_ov)
  have r4 := r3.sub (op_at hF)
  have r5 := r4.dup2 (op_at hF) (by rd_ov)
  have r6 := r5.dup2 (op_at hF) (by rd_ov)
  have r7 := r6.gt (op_at hF)
  have r8 := r7.iszero (op_at hF)
  have r9 := r8.push2 (1654 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r10 := r9.jumpiNT (op_at hF) hcond
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_2064_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan (x0 - x1) x0)) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 2064 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 2076 (blindAuction_block_2064_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_2064_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_2076`. -/
abbrev blindAuction_block_2076_stack {R : List U256} : List U256 :=
  ((1654 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 2076. -/
theorem blindAuction_block_2076 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 2076 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 2025 (blindAuction_block_2076_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have r1 := r0.push2 (1654 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r2 := r1.push2 (2025 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r3 := r2.jump (op_at hF) (by jump_dest)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_2076_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 2076 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 2025 (blindAuction_block_2076_stack (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_2076 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 2083. -/
theorem blindAuction_block_2083 (_hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork blindAuctionBytecode msg g e0 2083 R mem rdata st C)
    : RDinvalid fork msg e0 := by
  have r0 := h
  exact RD.invalid r0 (by decide) (by decide +kernel)

end BlindAuction.RuntimeBlocks
