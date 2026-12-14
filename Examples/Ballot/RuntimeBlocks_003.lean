import Reasoning.Reach
import Reasoning.Memory
import Reasoning.JumpDest
import Examples.Ballot.Bytecode

namespace Examples.Ballot.RuntimeBlocks

open EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `ballot_block_1763`. -/
abbrev ballot_block_1763_stack {msg : Message fork} {x1 : U256} {R : List U256} : List U256 :=
  ((loadWord msg.data x1.toNat 32) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1763. -/
theorem ballot_block_1763 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations ballotBytecode) x3.toNat = true)
    (h : RD fork ballotBytecode msg g e0 1763 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 x3.toNat (ballot_block_1763_stack (msg := msg) (x1 := x1) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1763) rfl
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
theorem ballot_block_1763_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations ballotBytecode) x3.toNat = true)
    (h : RD fork ballotBytecode msg g e0 1763 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 x3.toNat (ballot_block_1763_stack (msg := msg) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_1763 hF hvalid h)

/-- Final stack for bytecode block summary `ballot_block_1770_taken`. -/
abbrev ballot_block_1770_taken_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1770. -/
theorem ballot_block_1770_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1770 (x0 :: x1 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 1786 (ballot_block_1770_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (34)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1770) rfl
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
  have r9 := r8.push2 (1786 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiT d9.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 1786) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1770_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1770 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1786 (ballot_block_1770_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_1770_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `ballot_block_1770_fallthrough`. -/
abbrev ballot_block_1770_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1770. -/
theorem ballot_block_1770_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) = 0)
    (h : RD fork ballotBytecode msg g e0 1770 (x0 :: x1 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 1783 (ballot_block_1770_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (34)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1770) rfl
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
  have r9 := r8.push2 (1786 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiNT d9.head hcond
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1770_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) = 0)
    (h : RD fork ballotBytecode msg g e0 1770 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1783 (ballot_block_1770_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_1770_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 1783. -/
theorem ballot_block_1783 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 1783 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 1770) rfl).drop 10 1783 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `ballot_block_1786_taken`. -/
abbrev ballot_block_1786_taken_stack {msg : Message fork} {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((loadWord msg.data x1.toNat 32) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1786. -/
theorem ballot_block_1786_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (equal (loadWord msg.data x1.toNat 32) (bitwiseAnd (loadWord msg.data x1.toNat 32) ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1786 (x0 :: x1 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 1808 (ballot_block_1786_taken_stack (msg := msg) (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (47)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1786) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.calldataload d2.head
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
  have r9 := r8.dup2 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.and d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.eq d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (1808 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jumpiT d13.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 1808) rfl rfl)
  exact RD.normalizeCounters r14 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1786_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (equal (loadWord msg.data x1.toNat 32) (bitwiseAnd (loadWord msg.data x1.toNat 32) ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1786 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1808 (ballot_block_1786_taken_stack (msg := msg) (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_1786_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `ballot_block_1786_fallthrough`. -/
abbrev ballot_block_1786_fallthrough_stack {msg : Message fork} {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((loadWord msg.data x1.toNat 32) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1786. -/
theorem ballot_block_1786_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (equal (loadWord msg.data x1.toNat 32) (bitwiseAnd (loadWord msg.data x1.toNat 32) ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) = 0)
    (h : RD fork ballotBytecode msg g e0 1786 (x0 :: x1 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 1805 (ballot_block_1786_fallthrough_stack (msg := msg) (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (47)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1786) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.calldataload d2.head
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
  have r9 := r8.dup2 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.and d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.eq d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (1808 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jumpiNT d13.head hcond
  exact RD.normalizeCounters r14 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1786_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (equal (loadWord msg.data x1.toNat 32) (bitwiseAnd (loadWord msg.data x1.toNat 32) ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) = 0)
    (h : RD fork ballotBytecode msg g e0 1786 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1805 (ballot_block_1786_fallthrough_stack (msg := msg) (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_1786_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 1805. -/
theorem ballot_block_1805 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 1805 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 1786) rfl).drop 14 1805 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `ballot_block_1808`. -/
abbrev ballot_block_1808_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1808. -/
theorem ballot_block_1808 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations ballotBytecode) x4.toNat = true)
    (h : RD fork ballotBytecode msg g e0 1808 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 x4.toNat (ballot_block_1808_stack (x0 := x0) (R := R)) mem rdata st (C + (21)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1808) rfl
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
theorem ballot_block_1808_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations ballotBytecode) x4.toNat = true)
    (h : RD fork ballotBytecode msg g e0 1808 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 x4.toNat (ballot_block_1808_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_1808 hF hvalid h)

/-- Automatically generated RD summary for bytecode block at pc 1815. -/
theorem ballot_block_1815 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 1815 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1815) rfl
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

/-- Final stack for bytecode block summary `ballot_block_1835_taken`. -/
abbrev ballot_block_1835_taken_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((x1 + x0) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1835. -/
theorem ballot_block_1835_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan x0 (x1 + x0))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1835 (x0 :: x1 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 1866 (ballot_block_1835_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (35)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1835) rfl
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
  have r9 := r8.push2 (1866 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiT d9.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 1866) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1835_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan x0 (x1 + x0))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1835 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1866 (ballot_block_1835_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_1835_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `ballot_block_1835_fallthrough`. -/
abbrev ballot_block_1835_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((x1 + x0) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1835. -/
theorem ballot_block_1835_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan x0 (x1 + x0))) = 0)
    (h : RD fork ballotBytecode msg g e0 1835 (x0 :: x1 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 1847 (ballot_block_1835_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (35)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1835) rfl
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
  have r9 := r8.push2 (1866 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiNT d9.head hcond
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1835_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan x0 (x1 + x0))) = 0)
    (h : RD fork ballotBytecode msg g e0 1835 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1847 (ballot_block_1835_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_1835_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 1847. -/
theorem ballot_block_1847 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 1847 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 1835) rfl).drop 10 1847 rfl
  have r1 := r0.push4 (1313373041 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 5 rfl
  have r2 := r1.push1 (224 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.shl d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.mstoreW d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (17 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.push1 (4 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.mstoreW d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (36 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.push0 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  exact RD.genRev r10 d10.head

/-- Final stack for bytecode block summary `ballot_block_1866`. -/
abbrev ballot_block_1866_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1866. -/
theorem ballot_block_1866 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations ballotBytecode) x3.toNat = true)
    (h : RD fork ballotBytecode msg g e0 1866 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 x3.toNat (ballot_block_1866_stack (x0 := x0) (R := R)) mem rdata st (C + (19)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1866) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap3 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.jump d5.head hvalid
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1866_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations ballotBytecode) x3.toNat = true)
    (h : RD fork ballotBytecode msg g e0 1866 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 x3.toNat (ballot_block_1866_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_1866 hF hvalid h)

/-- Automatically generated RD summary for bytecode block at pc 1872. -/
theorem ballot_block_1872 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork ballotBytecode msg g e0 1872 R mem rdata st C)
    : RDinvalid fork msg e0 := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 1866) rfl).drop 6 1872 rfl
  exact RD.invalid r0 d0.data.fst d0.data.snd

end Examples.Ballot.RuntimeBlocks
