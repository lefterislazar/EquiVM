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

/-- Final stack for bytecode block summary `ballot_block_0_taken`. -/
abbrev ballot_block_0_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Final memory for bytecode block summary `ballot_block_0_taken`. -/
abbrev ballot_block_0_taken_memory {mem : ByteArray} : ByteArray :=
  (writeWord mem (64 : U256) (128 : U256))

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem ballot_block_0_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 0 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 15 (ballot_block_0_taken_stack (msg := msg) (R := R)) (ballot_block_0_taken_memory (mem := mem)) rdata st (C + (30 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 0) rfl
  have r1 := r0.push1 (128 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mstoreW d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (15 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 15) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_0_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 15 (ballot_block_0_taken_stack (msg := msg) (R := R)) (ballot_block_0_taken_memory (mem := mem)) rdata st C' := by
  exact RD.pack (ballot_block_0_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `ballot_block_0_fallthrough`. -/
abbrev ballot_block_0_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Final memory for bytecode block summary `ballot_block_0_fallthrough`. -/
abbrev ballot_block_0_fallthrough_memory {mem : ByteArray} : ByteArray :=
  (writeWord mem (64 : U256) (128 : U256))

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem ballot_block_0_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork ballotBytecode msg g e0 0 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 12 (ballot_block_0_fallthrough_stack (msg := msg) (R := R)) (ballot_block_0_fallthrough_memory (mem := mem)) rdata st (C + (30 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 0) rfl
  have r1 := r0.push1 (128 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mstoreW d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (15 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_0_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork ballotBytecode msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 12 (ballot_block_0_fallthrough_stack (msg := msg) (R := R)) (ballot_block_0_fallthrough_memory (mem := mem)) rdata st C' := by
  exact RD.pack (ballot_block_0_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 12. -/
theorem ballot_block_12 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 12 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 0) rfl).drop 8 12 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `ballot_block_15_taken`. -/
abbrev ballot_block_15_taken_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 15. -/
theorem ballot_block_15_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 15 (x0 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 133 (ballot_block_15_taken_stack (R := R)) mem rdata st (C + (24)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 15) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (4 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.calldatasize d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.lt d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (133 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 133) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_15_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 15 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 133 (ballot_block_15_taken_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_15_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `ballot_block_15_fallthrough`. -/
abbrev ballot_block_15_fallthrough_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 15. -/
theorem ballot_block_15_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) = 0)
    (h : RD fork ballotBytecode msg g e0 15 (x0 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 25 (ballot_block_15_fallthrough_stack (R := R)) mem rdata st (C + (24)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 15) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (4 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.calldatasize d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.lt d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (133 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_15_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) = 0)
    (h : RD fork ballotBytecode msg g e0 15 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 25 (ballot_block_15_fallthrough_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_15_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `ballot_block_25_taken`. -/
abbrev ballot_block_25_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((bitwiseShr (224 : U256) (loadWord msg.data 0 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 25. -/
theorem ballot_block_25_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (greaterThan (1621094845 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 25 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 88 (ballot_block_25_taken_stack (msg := msg) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 15) rfl).drop 7 25 rfl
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
  have r6 := r5.push4 (1621094845 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 5 rfl
  have r7 := r6.gt d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (88 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 88) rfl rfl)
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_25_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (greaterThan (1621094845 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 25 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 88 (ballot_block_25_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_25_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `ballot_block_25_fallthrough`. -/
abbrev ballot_block_25_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((bitwiseShr (224 : U256) (loadWord msg.data 0 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 25. -/
theorem ballot_block_25_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (greaterThan (1621094845 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) = 0)
    (h : RD fork ballotBytecode msg g e0 25 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 41 (ballot_block_25_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 15) rfl).drop 7 25 rfl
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
  have r6 := r5.push4 (1621094845 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 5 rfl
  have r7 := r6.gt d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (88 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_25_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (greaterThan (1621094845 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) = 0)
    (h : RD fork ballotBytecode msg g e0 25 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 41 (ballot_block_25_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_25_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 41. -/
theorem ballot_block_41_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1621094845 : U256) x0) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 41 (x0 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 264 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 15) rfl).drop 16 41 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (1621094845 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (264 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 264) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_41_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1621094845 : U256) x0) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 41 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 264 (x0 :: R) mem rdata st C' := by
  exact RD.pack (ballot_block_41_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 41. -/
theorem ballot_block_41_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1621094845 : U256) x0) = 0)
    (h : RD fork ballotBytecode msg g e0 41 (x0 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 52 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 15) rfl).drop 16 41 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (1621094845 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (264 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_41_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1621094845 : U256) x0) = 0)
    (h : RD fork ballotBytecode msg g e0 41 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 52 (x0 :: R) mem rdata st C' := by
  exact RD.pack (ballot_block_41_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 52. -/
theorem ballot_block_52_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2658897249 : U256) x0) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 52 (x0 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 286 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 15) rfl).drop 21 52 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (2658897249 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (286 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 286) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_52_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2658897249 : U256) x0) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 52 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 286 (x0 :: R) mem rdata st C' := by
  exact RD.pack (ballot_block_52_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 52. -/
theorem ballot_block_52_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2658897249 : U256) x0) = 0)
    (h : RD fork ballotBytecode msg g e0 52 (x0 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 63 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 15) rfl).drop 21 52 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (2658897249 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (286 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_52_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2658897249 : U256) x0) = 0)
    (h : RD fork ballotBytecode msg g e0 52 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 63 (x0 :: R) mem rdata st C' := by
  exact RD.pack (ballot_block_52_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 63. -/
theorem ballot_block_63_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2750157709 : U256) x0) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 63 (x0 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 305 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 15) rfl).drop 26 63 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (2750157709 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (305 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 305) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_63_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2750157709 : U256) x0) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 63 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 305 (x0 :: R) mem rdata st C' := by
  exact RD.pack (ballot_block_63_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 63. -/
theorem ballot_block_63_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2750157709 : U256) x0) = 0)
    (h : RD fork ballotBytecode msg g e0 63 (x0 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 74 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 15) rfl).drop 26 63 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (2750157709 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (305 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_63_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2750157709 : U256) x0) = 0)
    (h : RD fork ballotBytecode msg g e0 63 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 74 (x0 :: R) mem rdata st C' := by
  exact RD.pack (ballot_block_63_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 74. -/
theorem ballot_block_74_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (3803862000 : U256) x0) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 74 (x0 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 417 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 15) rfl).drop 31 74 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (3803862000 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (417 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 417) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_74_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (3803862000 : U256) x0) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 74 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 417 (x0 :: R) mem rdata st C' := by
  exact RD.pack (ballot_block_74_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 74. -/
theorem ballot_block_74_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (3803862000 : U256) x0) = 0)
    (h : RD fork ballotBytecode msg g e0 74 (x0 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 85 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 15) rfl).drop 31 74 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (3803862000 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (417 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_74_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (3803862000 : U256) x0) = 0)
    (h : RD fork ballotBytecode msg g e0 74 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 85 (x0 :: R) mem rdata st C' := by
  exact RD.pack (ballot_block_74_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 85. -/
theorem ballot_block_85 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 85 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 15) rfl).drop 36 85 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Automatically generated RD summary for bytecode block at pc 88. -/
theorem ballot_block_88_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (18987327 : U256) x0) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 88 (x0 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 137 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 88) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push4 (18987327 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 5 rfl
  have r4 := r3.eq d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (137 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 137) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_88_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (18987327 : U256) x0) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 88 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 137 (x0 :: R) mem rdata st C' := by
  exact RD.pack (ballot_block_88_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 88. -/
theorem ballot_block_88_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (18987327 : U256) x0) = 0)
    (h : RD fork ballotBytecode msg g e0 88 (x0 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 100 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 88) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push4 (18987327 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 5 rfl
  have r4 := r3.eq d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (137 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_88_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (18987327 : U256) x0) = 0)
    (h : RD fork ballotBytecode msg g e0 88 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 100 (x0 :: R) mem rdata st C' := by
  exact RD.pack (ballot_block_88_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 100. -/
theorem ballot_block_100_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (20770955 : U256) x0) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 100 (x0 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 158 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 88) rfl).drop 6 100 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (20770955 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (158 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 158) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_100_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (20770955 : U256) x0) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 100 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 158 (x0 :: R) mem rdata st C' := by
  exact RD.pack (ballot_block_100_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 100. -/
theorem ballot_block_100_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (20770955 : U256) x0) = 0)
    (h : RD fork ballotBytecode msg g e0 100 (x0 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 111 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 88) rfl).drop 6 100 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (20770955 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (158 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_100_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (20770955 : U256) x0) = 0)
    (h : RD fork ballotBytecode msg g e0 100 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 111 (x0 :: R) mem rdata st C' := by
  exact RD.pack (ballot_block_100_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 111. -/
theorem ballot_block_111_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (776042191 : U256) x0) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 111 (x0 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 203 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 88) rfl).drop 11 111 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (776042191 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (203 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 203) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_111_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (776042191 : U256) x0) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 111 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 203 (x0 :: R) mem rdata st C' := by
  exact RD.pack (ballot_block_111_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 111. -/
theorem ballot_block_111_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (776042191 : U256) x0) = 0)
    (h : RD fork ballotBytecode msg g e0 111 (x0 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 122 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 88) rfl).drop 11 111 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (776042191 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (203 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_111_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (776042191 : U256) x0) = 0)
    (h : RD fork ballotBytecode msg g e0 111 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 122 (x0 :: R) mem rdata st C' := by
  exact RD.pack (ballot_block_111_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 122. -/
theorem ballot_block_122_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1545185628 : U256) x0) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 122 (x0 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 245 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 88) rfl).drop 16 122 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (1545185628 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (245 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 245) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_122_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1545185628 : U256) x0) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 122 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 245 (x0 :: R) mem rdata st C' := by
  exact RD.pack (ballot_block_122_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 122. -/
theorem ballot_block_122_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1545185628 : U256) x0) = 0)
    (h : RD fork ballotBytecode msg g e0 122 (x0 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 133 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 88) rfl).drop 16 122 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (1545185628 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (245 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_122_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1545185628 : U256) x0) = 0)
    (h : RD fork ballotBytecode msg g e0 122 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 133 (x0 :: R) mem rdata st C' := by
  exact RD.pack (ballot_block_122_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 133. -/
theorem ballot_block_133 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 133 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 133) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head

/-- Final stack for bytecode block summary `ballot_block_137`. -/
abbrev ballot_block_137_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((4 : U256) :: (BitVec.ofNat 256 msg.data.size) :: (151 : U256) :: (156 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 137. -/
theorem ballot_block_137 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 137 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 1747 (ballot_block_137_stack (msg := msg) (R := R)) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 137) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (156 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (151 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.calldatasize d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (4 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push2 (1747 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Examples.Ballot.Bytecode.jumpdest_code (t := 1747) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_137_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 137 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1747 (ballot_block_137_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_137 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 151. -/
theorem ballot_block_151 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 151 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 425 R mem rdata st (C + (12)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 151) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (425 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.Ballot.Bytecode.jumpdest_code (t := 425) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_151_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 151 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 425 R mem rdata st C' := by
  exact RD.pack (ballot_block_151 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 156. -/
theorem ballot_block_156 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork ballotBytecode msg g e0 156 R mem rdata st C)
    : RDret fork msg e0 st .empty := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 156) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  exact r1.stop d1.head

/-- Final stack for bytecode block summary `ballot_block_158`. -/
abbrev ballot_block_158_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((4 : U256) :: (BitVec.ofNat 256 msg.data.size) :: (172 : U256) :: (177 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 158. -/
theorem ballot_block_158 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 158 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 1747 (ballot_block_158_stack (msg := msg) (R := R)) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 158) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (177 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (172 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.calldatasize d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (4 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push2 (1747 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Examples.Ballot.Bytecode.jumpdest_code (t := 1747) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_158_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 158 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1747 (ballot_block_158_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_158 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 172. -/
theorem ballot_block_172 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 172 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 671 R mem rdata st (C + (12)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 172) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (671 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.Ballot.Bytecode.jumpdest_code (t := 671) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_172_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 172 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 671 R mem rdata st C' := by
  exact RD.pack (ballot_block_172 hF hstack h)

/-- Final stack for bytecode block summary `ballot_block_177`. -/
abbrev ballot_block_177_stack {R : List U256} {m181 : U256} : List U256 :=
  (((64 : U256) + m181) :: R)

/-- Final memory for bytecode block summary `ballot_block_177`. -/
abbrev ballot_block_177_memory {mem : ByteArray} {x0 : U256} {x1 : U256} {m181 : U256} : ByteArray :=
  (writeWord (writeWord mem m181 x1) (m181 + (32 : U256)) x0)

/-- Automatically generated RD summary for bytecode block at pc 177. -/
theorem ballot_block_177 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {m181 : U256}
    (hstack : R.length + 5 ≤ 1024)
    (hm181 : Holds mem 64 (wordBytes m181))
    (h : RD fork ballotBytecode msg g e0 177 (x0 :: x1 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 194 (ballot_block_177_stack (R := R) (m181 := m181)) (ballot_block_177_memory (mem := mem) (x0 := x0) (x1 := x1) (m181 := m181)) rdata st (C + (43 + growCost mem [(m181, 32)] + growCost (writeWord mem m181 x1) [((m181 + (32 : U256)), 32)])) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 177) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.mloadHolds d3.head hm181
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
theorem ballot_block_177_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {m181 : U256}
    (hstack : R.length + 5 ≤ 1024)
    (hm181 : Holds mem 64 (wordBytes m181))
    (h : RD fork ballotBytecode msg g e0 177 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 194 (ballot_block_177_stack (R := R) (m181 := m181)) (ballot_block_177_memory (mem := mem) (x0 := x0) (x1 := x1) (m181 := m181)) rdata st C' := by
  exact RD.pack (ballot_block_177 hF hstack hm181 h)

/-- Automatically generated RD summary for bytecode block at pc 194. -/
theorem ballot_block_194 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m197 : U256} {out : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hm197 : Holds mem 64 (wordBytes m197))
    (hret : Holds mem m197.toNat out)
    (hretsize : out.size = (x0 - m197).toNat)
    (h : RD fork ballotBytecode msg g e0 194 (x0 :: R) mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 194) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm197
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

/-- Final stack for bytecode block summary `ballot_block_203`. -/
abbrev ballot_block_203_stack {msg : Message fork} {st : TransactionState} {R : List U256} : List U256 :=
  ((bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (0 : U256)))) :: (221 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 203. -/
theorem ballot_block_203 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 203 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 221 (ballot_block_203_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 203) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (221 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.swap1 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (1 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.push1 (1 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (160 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.shl d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.sub d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.and d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.dup2 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.jump d12.head (Examples.Ballot.Bytecode.jumpdest_code (t := 221) rfl rfl)
  exact ⟨_, by omega, r13⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_203_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 203 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 221 (ballot_block_203_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_203 hF hstack h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_221`. -/
abbrev ballot_block_221_stack {R : List U256} {m224 : U256} : List U256 :=
  (((32 : U256) + m224) :: R)

/-- Final memory for bytecode block summary `ballot_block_221`. -/
abbrev ballot_block_221_memory {mem : ByteArray} {x0 : U256} {m224 : U256} : ByteArray :=
  (writeWord mem m224 (bitwiseAnd x0 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))))

/-- Automatically generated RD summary for bytecode block at pc 221. -/
theorem ballot_block_221 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m224 : U256}
    (hstack : R.length + 5 ≤ 1024)
    (hm224 : Holds mem 64 (wordBytes m224))
    (h : RD fork ballotBytecode msg g e0 221 (x0 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 194 (ballot_block_221_stack (R := R) (m224 := m224)) (ballot_block_221_memory (mem := mem) (x0 := x0) (m224 := m224)) rdata st (C + (54 + growCost mem [(m224, 32)])) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 221) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm224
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
  have r16 := r15.push2 (194 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jump d16.head (Examples.Ballot.Bytecode.jumpdest_code (t := 194) rfl rfl)
  exact RD.normalizeCounters r17 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_221_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m224 : U256}
    (hstack : R.length + 5 ≤ 1024)
    (hm224 : Holds mem 64 (wordBytes m224))
    (h : RD fork ballotBytecode msg g e0 221 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 194 (ballot_block_221_stack (R := R) (m224 := m224)) (ballot_block_221_memory (mem := mem) (x0 := x0) (m224 := m224)) rdata st C' := by
  exact RD.pack (ballot_block_221 hF hstack hm224 h)

/-- Final stack for bytecode block summary `ballot_block_245`. -/
abbrev ballot_block_245_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((4 : U256) :: (BitVec.ofNat 256 msg.data.size) :: (259 : U256) :: (156 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 245. -/
theorem ballot_block_245 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 245 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 1770 (ballot_block_245_stack (msg := msg) (R := R)) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 245) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (156 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (259 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.calldatasize d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (4 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push2 (1770 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Examples.Ballot.Bytecode.jumpdest_code (t := 1770) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_245_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 245 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1770 (ballot_block_245_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_245 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 259. -/
theorem ballot_block_259 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 259 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 715 R mem rdata st (C + (12)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 259) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (715 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.Ballot.Bytecode.jumpdest_code (t := 715) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_259_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 259 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 715 R mem rdata st C' := by
  exact RD.pack (ballot_block_259 hF hstack h)

/-- Final stack for bytecode block summary `ballot_block_264`. -/
abbrev ballot_block_264_stack {R : List U256} : List U256 :=
  ((272 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 264. -/
theorem ballot_block_264 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 264 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 1315 (ballot_block_264_stack (R := R)) mem rdata st (C + (15)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 264) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (272 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (1315 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jump d3.head (Examples.Ballot.Bytecode.jumpdest_code (t := 1315) rfl rfl)
  exact RD.normalizeCounters r4 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_264_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 264 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1315 (ballot_block_264_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_264 hF hstack h)

/-- Final stack for bytecode block summary `ballot_block_272`. -/
abbrev ballot_block_272_stack {R : List U256} {m275 : U256} : List U256 :=
  (((32 : U256) + m275) :: R)

/-- Final memory for bytecode block summary `ballot_block_272`. -/
abbrev ballot_block_272_memory {mem : ByteArray} {x0 : U256} {m275 : U256} : ByteArray :=
  (writeWord mem m275 x0)

/-- Automatically generated RD summary for bytecode block at pc 272. -/
theorem ballot_block_272 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m275 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm275 : Holds mem 64 (wordBytes m275))
    (h : RD fork ballotBytecode msg g e0 272 (x0 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 194 (ballot_block_272_stack (R := R) (m275 := m275)) (ballot_block_272_memory (mem := mem) (x0 := x0) (m275 := m275)) rdata st (C + (33 + growCost mem [(m275, 32)])) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 272) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm275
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
  have r9 := r8.push2 (194 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jump d9.head (Examples.Ballot.Bytecode.jumpdest_code (t := 194) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_272_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m275 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm275 : Holds mem 64 (wordBytes m275))
    (h : RD fork ballotBytecode msg g e0 272 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 194 (ballot_block_272_stack (R := R) (m275 := m275)) (ballot_block_272_memory (mem := mem) (x0 := x0) (m275 := m275)) rdata st C' := by
  exact RD.pack (ballot_block_272 hF hstack hm275 h)

/-- Final stack for bytecode block summary `ballot_block_286`. -/
abbrev ballot_block_286_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((4 : U256) :: (BitVec.ofNat 256 msg.data.size) :: (300 : U256) :: (156 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 286. -/
theorem ballot_block_286 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 286 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 1770 (ballot_block_286_stack (msg := msg) (R := R)) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 286) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (156 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (300 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.calldatasize d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (4 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push2 (1770 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Examples.Ballot.Bytecode.jumpdest_code (t := 1770) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_286_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 286 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1770 (ballot_block_286_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_286 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 300. -/
theorem ballot_block_300 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 300 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 1425 R mem rdata st (C + (12)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 300) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (1425 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.Ballot.Bytecode.jumpdest_code (t := 1425) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_300_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 300 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1425 R mem rdata st C' := by
  exact RD.pack (ballot_block_300 hF hstack h)

/-- Final stack for bytecode block summary `ballot_block_305`. -/
abbrev ballot_block_305_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((4 : U256) :: (BitVec.ofNat 256 msg.data.size) :: (319 : U256) :: (370 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 305. -/
theorem ballot_block_305 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 305 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 1770 (ballot_block_305_stack (msg := msg) (R := R)) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 305) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (370 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (319 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.calldatasize d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (4 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push2 (1770 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Examples.Ballot.Bytecode.jumpdest_code (t := 1770) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_305_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 305 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1770 (ballot_block_305_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_305 hF hstack h)

/-- Final stack for bytecode block summary `ballot_block_319`. -/
abbrev ballot_block_319_stack {msg : Message fork} {st : TransactionState} {x1 : U256} {R : List U256} {kb335 : ByteArray} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes ((keccak kb335) + (2 : U256)))) :: (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) (div (st.getStorage msg.currentTarget (U256.toBeBytes ((keccak kb335) + (1 : U256)))) (256 : U256))) :: (bitwiseAnd (st.getStorage msg.currentTarget (U256.toBeBytes ((keccak kb335) + (1 : U256)))) (255 : U256)) :: (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb335))) :: x1 :: R)

/-- Final memory for bytecode block summary `ballot_block_319`. -/
abbrev ballot_block_319_memory {mem : ByteArray} {x0 : U256} : ByteArray :=
  (writeWord (writeWord mem (32 : U256) (1 : U256)) (0 : U256) x0)

/-- Automatically generated RD summary for bytecode block at pc 319. -/
theorem ballot_block_319 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb335 : ByteArray}
    (hstack : R.length + 8 ≤ 1024)
    (hk335 : Holds (writeWord (writeWord mem (32 : U256) (1 : U256)) (0 : U256) x0) 0 kb335)
    (hks335 : kb335.size = 64)
    (hvalid : isValidJumpDest (validJumpDestinations ballotBytecode) x1.toNat = true)
    (h : RD fork ballotBytecode msg g e0 319 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 x1.toNat (ballot_block_319_stack (msg := msg) (st := st) (x1 := x1) (R := R) (kb335 := kb335)) (ballot_block_319_memory (mem := mem) (x0 := x0)) rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 319) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (32 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.mstoreW d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap2 d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.dup3 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.mstoreW d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (64 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.swap1 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.swap2 d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.keccakHolds d13.head hk335 hks335 rfl
  have d14 := d13.next 1 rfl
  have r15 := r14.dup1 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  obtain ⟨C1, hC1, r16⟩ := r15.sload d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.swap2 d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.dup2 d17.head (by rd_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.add d18.head
  have d19 := d18.next 1 rfl
  obtain ⟨C2, hC2, r20⟩ := r19.sload d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (2 : U256) d20.head d20.data (by rd_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.swap1 d21.head
  have d22 := d21.next 1 rfl
  have r23 := r22.swap2 d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.add d23.head
  have d24 := d23.next 1 rfl
  obtain ⟨C3, hC3, r25⟩ := r24.sload d24.head (by rd_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push1 (255 : U256) d25.head d25.data (by rd_ov)
  have d26 := d25.next 2 rfl
  have r27 := r26.dup3 d26.head (by rd_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.and d27.head
  have d28 := d27.next 1 rfl
  have r29 := r28.swap2 d28.head
  have d29 := d28.next 1 rfl
  have r30 := r29.push2 (256 : U256) d29.head d29.data (by rd_ov)
  have d30 := d29.next 3 rfl
  have r31 := r30.swap1 d30.head
  have d31 := d30.next 1 rfl
  have r32 := r31.div d31.head
  have d32 := d31.next 1 rfl
  have r33 := r32.push1 (1 : U256) d32.head d32.data (by rd_ov)
  have d33 := d32.next 2 rfl
  have r34 := r33.push1 (1 : U256) d33.head d33.data (by rd_ov)
  have d34 := d33.next 2 rfl
  have r35 := r34.push1 (160 : U256) d34.head d34.data (by rd_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.shl d35.head
  have d36 := d35.next 1 rfl
  have r37 := r36.sub d36.head
  have d37 := d36.next 1 rfl
  have r38 := r37.and d37.head
  have d38 := d37.next 1 rfl
  have r39 := r38.swap1 d38.head
  have d39 := d38.next 1 rfl
  have r40 := r39.dup5 d39.head (by rd_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.jump d40.head hvalid
  exact ⟨_, by omega, r41⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_319_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb335 : ByteArray}
    (hstack : R.length + 8 ≤ 1024)
    (hk335 : Holds (writeWord (writeWord mem (32 : U256) (1 : U256)) (0 : U256) x0) 0 kb335)
    (hks335 : kb335.size = 64)
    (hvalid : isValidJumpDest (validJumpDestinations ballotBytecode) x1.toNat = true)
    (h : RD fork ballotBytecode msg g e0 319 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 x1.toNat (ballot_block_319_stack (msg := msg) (st := st) (x1 := x1) (R := R) (kb335 := kb335)) (ballot_block_319_memory (mem := mem) (x0 := x0)) rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_319 hF hstack hk335 hks335 hvalid h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_370`. -/
abbrev ballot_block_370_stack {R : List U256} {m373 : U256} : List U256 :=
  (((128 : U256) + m373) :: R)

/-- Final memory for bytecode block summary `ballot_block_370`. -/
abbrev ballot_block_370_memory {mem : ByteArray} {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {m373 : U256} : ByteArray :=
  (writeWord (writeWord (writeWord (writeWord mem m373 x3) (m373 + (32 : U256)) (isZero (isZero x2))) (m373 + (64 : U256)) (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) x1)) (m373 + (96 : U256)) x0)

/-- Automatically generated RD summary for bytecode block at pc 370. -/
theorem ballot_block_370 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256} {m373 : U256}
    (hstack : R.length + 7 ≤ 1024)
    (hm373 : Holds mem 64 (wordBytes m373))
    (h : RD fork ballotBytecode msg g e0 370 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 194 (ballot_block_370_stack (R := R) (m373 := m373)) (ballot_block_370_memory (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (m373 := m373)) rdata st (C + (114 + growCost mem [(m373, 32)] + growCost (writeWord mem m373 x3) [((m373 + (32 : U256)), 32)] + growCost (writeWord (writeWord mem m373 x3) (m373 + (32 : U256)) (isZero (isZero x2))) [((m373 + (64 : U256)), 32)] + growCost (writeWord (writeWord (writeWord mem m373 x3) (m373 + (32 : U256)) (isZero (isZero x2))) (m373 + (64 : U256)) (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) x1)) [((m373 + (96 : U256)), 32)])) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 370) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm373
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (194 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.swap5 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap4 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.swap3 d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.swap2 d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.swap4 d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup5 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.swap2 d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.iszero d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.iszero d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (32 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.dup5 d16.head (by rd_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.add d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.mstoreW d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.push1 (1 : U256) d19.head d19.data (by rd_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.push1 (1 : U256) d20.head d20.data (by rd_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.push1 (160 : U256) d21.head d21.data (by rd_ov)
  have d22 := d21.next 2 rfl
  have r23 := r22.shl d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.sub d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.and d24.head
  have d25 := d24.next 1 rfl
  have r26 := r25.push1 (64 : U256) d25.head d25.data (by rd_ov)
  have d26 := d25.next 2 rfl
  have r27 := r26.dup4 d26.head (by rd_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.add d27.head
  have d28 := d27.next 1 rfl
  have r29 := r28.mstoreW d28.head
  have d29 := d28.next 1 rfl
  have r30 := r29.push1 (96 : U256) d29.head d29.data (by rd_ov)
  have d30 := d29.next 2 rfl
  have r31 := r30.dup3 d30.head (by rd_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.add d31.head
  have d32 := d31.next 1 rfl
  have r33 := r32.mstoreW d32.head
  have d33 := d32.next 1 rfl
  have r34 := r33.push1 (128 : U256) d33.head d33.data (by rd_ov)
  have d34 := d33.next 2 rfl
  have r35 := r34.add d34.head
  have d35 := d34.next 1 rfl
  have r36 := r35.swap1 d35.head
  have d36 := d35.next 1 rfl
  have r37 := r36.jump d36.head (Examples.Ballot.Bytecode.jumpdest_code (t := 194) rfl rfl)
  exact RD.normalizeCounters r37 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_370_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256} {m373 : U256}
    (hstack : R.length + 7 ≤ 1024)
    (hm373 : Holds mem 64 (wordBytes m373))
    (h : RD fork ballotBytecode msg g e0 370 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 194 (ballot_block_370_stack (R := R) (m373 := m373)) (ballot_block_370_memory (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (m373 := m373)) rdata st C' := by
  exact RD.pack (ballot_block_370 hF hstack hm373 h)

/-- Final stack for bytecode block summary `ballot_block_417`. -/
abbrev ballot_block_417_stack {R : List U256} : List U256 :=
  ((272 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 417. -/
theorem ballot_block_417 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 417 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 1700 (ballot_block_417_stack (R := R)) mem rdata st (C + (15)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 417) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (272 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (1700 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jump d3.head (Examples.Ballot.Bytecode.jumpdest_code (t := 1700) rfl rfl)
  exact RD.normalizeCounters r4 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_417_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 417 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1700 (ballot_block_417_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_417 hF hstack h)

/-- Final stack for bytecode block summary `ballot_block_425_taken`. -/
abbrev ballot_block_425_taken_stack {R : List U256} {kb439 : ByteArray} : List U256 :=
  ((keccak kb439) :: R)

/-- Final memory for bytecode block summary `ballot_block_425_taken`. -/
abbrev ballot_block_425_taken_memory {msg : Message fork} {mem : ByteArray} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (1 : U256))

/-- Automatically generated RD summary for bytecode block at pc 425. -/
theorem ballot_block_425_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {kb439 : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hk439 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (1 : U256)) 0 kb439)
    (hks439 : kb439.size = 64)
    (hcond : ((0 : U256) - (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb439)))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 425 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 516 (ballot_block_425_taken_stack (R := R) (kb439 := kb439)) (ballot_block_425_taken_memory (msg := msg) (mem := mem)) rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 425) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.caller d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.mstoreW d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (1 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (32 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.mstoreW d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (64 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.keccakHolds d11.head hk439 hks439 rfl
  have d12 := d11.next 1 rfl
  have r13 := r12.dup1 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  obtain ⟨C1, hC1, r14⟩ := r13.sload d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.swap2 d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.sub d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (516 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.jumpiT d18.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 516) rfl rfl)
  exact ⟨_, by omega, r19⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_425_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {kb439 : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hk439 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (1 : U256)) 0 kb439)
    (hks439 : kb439.size = 64)
    (hcond : ((0 : U256) - (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb439)))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 425 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 516 (ballot_block_425_taken_stack (R := R) (kb439 := kb439)) (ballot_block_425_taken_memory (msg := msg) (mem := mem)) rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_425_taken hF hstack hk439 hks439 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_425_fallthrough`. -/
abbrev ballot_block_425_fallthrough_stack {R : List U256} {kb439 : ByteArray} : List U256 :=
  ((keccak kb439) :: R)

/-- Final memory for bytecode block summary `ballot_block_425_fallthrough`. -/
abbrev ballot_block_425_fallthrough_memory {msg : Message fork} {mem : ByteArray} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (1 : U256))

/-- Automatically generated RD summary for bytecode block at pc 425. -/
theorem ballot_block_425_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {kb439 : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hk439 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (1 : U256)) 0 kb439)
    (hks439 : kb439.size = 64)
    (hcond : ((0 : U256) - (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb439)))) = 0)
    (h : RD fork ballotBytecode msg g e0 425 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 449 (ballot_block_425_fallthrough_stack (R := R) (kb439 := kb439)) (ballot_block_425_fallthrough_memory (msg := msg) (mem := mem)) rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 425) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.caller d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.mstoreW d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (1 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (32 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.mstoreW d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (64 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.keccakHolds d11.head hk439 hks439 rfl
  have d12 := d11.next 1 rfl
  have r13 := r12.dup1 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  obtain ⟨C1, hC1, r14⟩ := r13.sload d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.swap2 d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.sub d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (516 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.jumpiNT d18.head hcond
  exact ⟨_, by omega, r19⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_425_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {kb439 : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hk439 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (1 : U256)) 0 kb439)
    (hks439 : kb439.size = 64)
    (hcond : ((0 : U256) - (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb439)))) = 0)
    (h : RD fork ballotBytecode msg g e0 425 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 449 (ballot_block_425_fallthrough_stack (R := R) (kb439 := kb439)) (ballot_block_425_fallthrough_memory (msg := msg) (mem := mem)) rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_425_fallthrough hF hstack hk439 hks439 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_449`. -/
abbrev ballot_block_449_stack {R : List U256} {m451 : U256} : List U256 :=
  (((100 : U256) + m451) :: R)

/-- Final memory for bytecode block summary `ballot_block_449`. -/
abbrev ballot_block_449_memory {mem : ByteArray} {m451 : U256} : ByteArray :=
  (writeWord (writeWord (writeWord (writeWord mem m451 (bitwiseShl (229 : U256) (4594637 : U256))) (m451 + (4 : U256)) (32 : U256)) (m451 + (36 : U256)) (20 : U256)) (m451 + (68 : U256)) (bitwiseShl (96 : U256) (0x486173206e6f20726967687420746f20766f7465 : U256)))

/-- Automatically generated RD summary for bytecode block at pc 449. -/
theorem ballot_block_449 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m451 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm451 : Holds mem 64 (wordBytes m451))
    (h : RD fork ballotBytecode msg g e0 449 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 507 (ballot_block_449_stack (R := R) (m451 := m451)) (ballot_block_449_memory (mem := mem) (m451 := m451)) rdata st (C + (78 + growCost mem [(m451, 32)] + growCost (writeWord mem m451 (bitwiseShl (229 : U256) (4594637 : U256))) [((m451 + (4 : U256)), 32)] + growCost (writeWord (writeWord mem m451 (bitwiseShl (229 : U256) (4594637 : U256))) (m451 + (4 : U256)) (32 : U256)) [((m451 + (36 : U256)), 32)] + growCost (writeWord (writeWord (writeWord mem m451 (bitwiseShl (229 : U256) (4594637 : U256))) (m451 + (4 : U256)) (32 : U256)) (m451 + (36 : U256)) (20 : U256)) [((m451 + (68 : U256)), 32)])) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 425) rfl).drop 19 449 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mloadHolds d1.head hm451
  have d2 := d1.next 1 rfl
  have r3 := r2.push3 (4594637 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 4 rfl
  have r4 := r3.push1 (229 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (32 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push1 (4 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup3 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (20 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (36 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.dup3 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.add d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.mstoreW d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push20 (0x486173206e6f20726967687420746f20766f7465 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 21 rfl
  have r19 := r18.push1 (96 : U256) d18.head d18.data (by rd_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.shl d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (68 : U256) d20.head d20.data (by rd_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.dup3 d21.head (by rd_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.add d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.mstoreW d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.push1 (100 : U256) d24.head d24.data (by rd_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.add d25.head
  exact RD.normalizeCounters r26 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_449_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m451 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm451 : Holds mem 64 (wordBytes m451))
    (h : RD fork ballotBytecode msg g e0 449 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 507 (ballot_block_449_stack (R := R) (m451 := m451)) (ballot_block_449_memory (mem := mem) (m451 := m451)) rdata st C' := by
  exact RD.pack (ballot_block_449 hF hstack hm451 h)

/-- Automatically generated RD summary for bytecode block at pc 507. -/
theorem ballot_block_507 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m510 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm510 : Holds mem 64 (wordBytes m510))
    (h : RD fork ballotBytecode msg g e0 507 (x0 :: R) mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 507) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm510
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

/-- Automatically generated RD summary for bytecode block at pc 516. -/
theorem ballot_block_516_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero (bitwiseAnd (255 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (x0 + (1 : U256)))))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 516 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 586 (x0 :: R) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 516) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head
  have d4 := d3.next 1 rfl
  obtain ⟨C1, hC1, r5⟩ := r4.sload d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (255 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.and d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.iszero d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (586 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiT d9.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 586) rfl rfl)
  exact ⟨_, by omega, r10⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_516_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero (bitwiseAnd (255 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (x0 + (1 : U256)))))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 516 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 586 (x0 :: R) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_516_taken hF hstack hcond h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 516. -/
theorem ballot_block_516_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero (bitwiseAnd (255 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (x0 + (1 : U256)))))) = 0)
    (h : RD fork ballotBytecode msg g e0 516 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 530 (x0 :: R) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 516) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head
  have d4 := d3.next 1 rfl
  obtain ⟨C1, hC1, r5⟩ := r4.sload d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (255 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.and d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.iszero d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (586 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiNT d9.head hcond
  exact ⟨_, by omega, r10⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_516_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero (bitwiseAnd (255 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (x0 + (1 : U256)))))) = 0)
    (h : RD fork ballotBytecode msg g e0 516 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 530 (x0 :: R) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_516_fallthrough hF hstack hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_530`. -/
abbrev ballot_block_530_stack {R : List U256} {m532 : U256} : List U256 :=
  (((100 : U256) + m532) :: R)

/-- Final memory for bytecode block summary `ballot_block_530`. -/
abbrev ballot_block_530_memory {mem : ByteArray} {m532 : U256} : ByteArray :=
  (writeWord (writeWord (writeWord (writeWord mem m532 (bitwiseShl (229 : U256) (4594637 : U256))) (m532 + (4 : U256)) (32 : U256)) (m532 + (36 : U256)) (14 : U256)) (m532 + (68 : U256)) (bitwiseShl (145 : U256) (0x20b63932b0b23c903b37ba32b217 : U256)))

/-- Automatically generated RD summary for bytecode block at pc 530. -/
theorem ballot_block_530 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m532 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm532 : Holds mem 64 (wordBytes m532))
    (h : RD fork ballotBytecode msg g e0 530 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 507 (ballot_block_530_stack (R := R) (m532 := m532)) (ballot_block_530_memory (mem := mem) (m532 := m532)) rdata st (C + (89 + growCost mem [(m532, 32)] + growCost (writeWord mem m532 (bitwiseShl (229 : U256) (4594637 : U256))) [((m532 + (4 : U256)), 32)] + growCost (writeWord (writeWord mem m532 (bitwiseShl (229 : U256) (4594637 : U256))) (m532 + (4 : U256)) (32 : U256)) [((m532 + (36 : U256)), 32)] + growCost (writeWord (writeWord (writeWord mem m532 (bitwiseShl (229 : U256) (4594637 : U256))) (m532 + (4 : U256)) (32 : U256)) (m532 + (36 : U256)) (14 : U256)) [((m532 + (68 : U256)), 32)])) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 516) rfl).drop 10 530 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mloadHolds d1.head hm532
  have d2 := d1.next 1 rfl
  have r3 := r2.push3 (4594637 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 4 rfl
  have r4 := r3.push1 (229 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (32 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push1 (4 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup3 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (14 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (36 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.dup3 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.add d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.mstoreW d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push14 (0x20b63932b0b23c903b37ba32b217 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 15 rfl
  have r19 := r18.push1 (145 : U256) d18.head d18.data (by rd_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.shl d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (68 : U256) d20.head d20.data (by rd_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.dup3 d21.head (by rd_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.add d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.mstoreW d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.push1 (100 : U256) d24.head d24.data (by rd_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.add d25.head
  have d26 := d25.next 1 rfl
  have r27 := r26.push2 (507 : U256) d26.head d26.data (by rd_ov)
  have d27 := d26.next 3 rfl
  have r28 := r27.jump d27.head (Examples.Ballot.Bytecode.jumpdest_code (t := 507) rfl rfl)
  exact RD.normalizeCounters r28 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_530_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m532 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm532 : Holds mem 64 (wordBytes m532))
    (h : RD fork ballotBytecode msg g e0 530 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 507 (ballot_block_530_stack (R := R) (m532 := m532)) (ballot_block_530_memory (mem := mem) (m532 := m532)) rdata st C' := by
  exact RD.pack (ballot_block_530 hF hstack hm532 h)

/-- Final stack for bytecode block summary `ballot_block_586_taken`. -/
abbrev ballot_block_586_taken_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  (x1 :: (2 : U256) :: ((sstoreState (sstoreState st msg.currentTarget (U256.toBeBytes ((1 : U256) + x0)) (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) + x0)))))) msg.currentTarget (U256.toBeBytes (x0 + (2 : U256))) x1).getStorage msg.currentTarget (U256.toBeBytes x0)) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 586. -/
theorem ballot_block_586_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hcond : (lessThan x1 ((sstoreState (sstoreState st msg.currentTarget (U256.toBeBytes ((1 : U256) + x0)) (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) + x0)))))) msg.currentTarget (U256.toBeBytes (x0 + (2 : U256))) x1).getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 586 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 633 (ballot_block_586_taken_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (R := R)) mem rdata (sstoreState (sstoreState st msg.currentTarget (U256.toBeBytes ((1 : U256) + x0)) (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) + x0)))))) msg.currentTarget (U256.toBeBytes (x0 + (2 : U256))) x1) C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 586) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  obtain ⟨C1, hC1, r7⟩ := r6.sload d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (255 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.not d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.and d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.swap1 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.swap2 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.or d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head
  have d14 := d13.next 1 rfl
  obtain ⟨C2, hC2, r15⟩ := r14.sstore d14.head hstatic
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (2 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.dup1 d16.head (by rd_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.dup3 d17.head (by rd_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.add d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.dup4 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.swap1 d20.head
  have d21 := d20.next 1 rfl
  obtain ⟨C3, hC3, r22⟩ := r21.sstore d21.head hstatic
  have d22 := d21.next 1 rfl
  have r23 := r22.dup2 d22.head (by rd_ov)
  have d23 := d22.next 1 rfl
  obtain ⟨C4, hC4, r24⟩ := r23.sload d23.head (by rd_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.dup2 d24.head (by rd_ov)
  have d25 := d24.next 1 rfl
  obtain ⟨C5, hC5, r26⟩ := r25.sload d25.head (by rd_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.swap1 d26.head
  have d27 := d26.next 1 rfl
  have r28 := r27.swap2 d27.head
  have d28 := d27.next 1 rfl
  have r29 := r28.swap1 d28.head
  have d29 := d28.next 1 rfl
  have r30 := r29.dup5 d29.head (by rd_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.swap1 d30.head
  have d31 := d30.next 1 rfl
  have r32 := r31.dup2 d31.head (by rd_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.lt d32.head
  have d33 := d32.next 1 rfl
  have r34 := r33.push2 (633 : U256) d33.head d33.data (by rd_ov)
  have d34 := d33.next 3 rfl
  have r35 := r34.jumpiT d34.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 633) rfl rfl)
  exact ⟨_, by omega, r35⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_586_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hcond : (lessThan x1 ((sstoreState (sstoreState st msg.currentTarget (U256.toBeBytes ((1 : U256) + x0)) (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) + x0)))))) msg.currentTarget (U256.toBeBytes (x0 + (2 : U256))) x1).getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 586 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 633 (ballot_block_586_taken_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (R := R)) mem rdata (sstoreState (sstoreState st msg.currentTarget (U256.toBeBytes ((1 : U256) + x0)) (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) + x0)))))) msg.currentTarget (U256.toBeBytes (x0 + (2 : U256))) x1) C' := by
  obtain ⟨C, -, h⟩ := ballot_block_586_taken hF hstack hstatic hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_586_fallthrough`. -/
abbrev ballot_block_586_fallthrough_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  (x1 :: (2 : U256) :: ((sstoreState (sstoreState st msg.currentTarget (U256.toBeBytes ((1 : U256) + x0)) (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) + x0)))))) msg.currentTarget (U256.toBeBytes (x0 + (2 : U256))) x1).getStorage msg.currentTarget (U256.toBeBytes x0)) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 586. -/
theorem ballot_block_586_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hcond : (lessThan x1 ((sstoreState (sstoreState st msg.currentTarget (U256.toBeBytes ((1 : U256) + x0)) (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) + x0)))))) msg.currentTarget (U256.toBeBytes (x0 + (2 : U256))) x1).getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) = 0)
    (h : RD fork ballotBytecode msg g e0 586 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 626 (ballot_block_586_fallthrough_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (R := R)) mem rdata (sstoreState (sstoreState st msg.currentTarget (U256.toBeBytes ((1 : U256) + x0)) (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) + x0)))))) msg.currentTarget (U256.toBeBytes (x0 + (2 : U256))) x1) C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 586) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  obtain ⟨C1, hC1, r7⟩ := r6.sload d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (255 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.not d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.and d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.swap1 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.swap2 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.or d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head
  have d14 := d13.next 1 rfl
  obtain ⟨C2, hC2, r15⟩ := r14.sstore d14.head hstatic
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (2 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.dup1 d16.head (by rd_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.dup3 d17.head (by rd_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.add d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.dup4 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.swap1 d20.head
  have d21 := d20.next 1 rfl
  obtain ⟨C3, hC3, r22⟩ := r21.sstore d21.head hstatic
  have d22 := d21.next 1 rfl
  have r23 := r22.dup2 d22.head (by rd_ov)
  have d23 := d22.next 1 rfl
  obtain ⟨C4, hC4, r24⟩ := r23.sload d23.head (by rd_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.dup2 d24.head (by rd_ov)
  have d25 := d24.next 1 rfl
  obtain ⟨C5, hC5, r26⟩ := r25.sload d25.head (by rd_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.swap1 d26.head
  have d27 := d26.next 1 rfl
  have r28 := r27.swap2 d27.head
  have d28 := d27.next 1 rfl
  have r29 := r28.swap1 d28.head
  have d29 := d28.next 1 rfl
  have r30 := r29.dup5 d29.head (by rd_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.swap1 d30.head
  have d31 := d30.next 1 rfl
  have r32 := r31.dup2 d31.head (by rd_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.lt d32.head
  have d33 := d32.next 1 rfl
  have r34 := r33.push2 (633 : U256) d33.head d33.data (by rd_ov)
  have d34 := d33.next 3 rfl
  have r35 := r34.jumpiNT d34.head hcond
  exact ⟨_, by omega, r35⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_586_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hcond : (lessThan x1 ((sstoreState (sstoreState st msg.currentTarget (U256.toBeBytes ((1 : U256) + x0)) (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) + x0)))))) msg.currentTarget (U256.toBeBytes (x0 + (2 : U256))) x1).getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) = 0)
    (h : RD fork ballotBytecode msg g e0 586 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 626 (ballot_block_586_fallthrough_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (R := R)) mem rdata (sstoreState (sstoreState st msg.currentTarget (U256.toBeBytes ((1 : U256) + x0)) (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) + x0)))))) msg.currentTarget (U256.toBeBytes (x0 + (2 : U256))) x1) C' := by
  obtain ⟨C, -, h⟩ := ballot_block_586_fallthrough hF hstack hstatic hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_626`. -/
abbrev ballot_block_626_stack {R : List U256} : List U256 :=
  ((633 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 626. -/
theorem ballot_block_626 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 626 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 1815 (ballot_block_626_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 586) rfl).drop 35 626 rfl
  have r1 := r0.push2 (633 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (1815 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.Ballot.Bytecode.jumpdest_code (t := 1815) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_626_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 626 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1815 (ballot_block_626_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_626 hF hstack h)

/-- Final stack for bytecode block summary `ballot_block_633`. -/
abbrev ballot_block_633_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {x2 : U256} {R : List U256} {kb640 : ByteArray} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) + (((2 : U256) * x0) + (keccak kb640))))) :: x2 :: (662 : U256) :: (0 : U256) :: ((1 : U256) + (((2 : U256) * x0) + (keccak kb640))) :: x2 :: R)

/-- Final memory for bytecode block summary `ballot_block_633`. -/
abbrev ballot_block_633_memory {mem : ByteArray} {x1 : U256} : ByteArray :=
  (writeWord mem (0 : U256) x1)

/-- Automatically generated RD summary for bytecode block at pc 633. -/
theorem ballot_block_633 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256} {kb640 : ByteArray}
    (hstack : R.length + 7 ≤ 1024)
    (hk640 : Holds (writeWord mem (0 : U256) x1) 0 kb640)
    (hks640 : kb640.size = 32)
    (h : RD fork ballotBytecode msg g e0 633 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1835 (ballot_block_633_stack (msg := msg) (st := st) (x0 := x0) (x2 := x2) (R := R) (kb640 := kb640)) (ballot_block_633_memory (mem := mem) (x1 := x1)) rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 633) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.mstoreW d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (32 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push0 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.keccakHolds d6.head hk640 hks640 rfl
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (2 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.mul d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (1 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.add d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.push0 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup3 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup3 d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  obtain ⟨C1, hC1, r17⟩ := r16.sload d16.head (by rd_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (662 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.swap2 d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.swap1 d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.push2 (1835 : U256) d20.head d20.data (by rd_ov)
  have d21 := d20.next 3 rfl
  have r22 := r21.jump d21.head (Examples.Ballot.Bytecode.jumpdest_code (t := 1835) rfl rfl)
  exact ⟨_, by omega, r22⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_633_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256} {kb640 : ByteArray}
    (hstack : R.length + 7 ≤ 1024)
    (hk640 : Holds (writeWord mem (0 : U256) x1) 0 kb640)
    (hks640 : kb640.size = 32)
    (h : RD fork ballotBytecode msg g e0 633 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1835 (ballot_block_633_stack (msg := msg) (st := st) (x0 := x0) (x2 := x2) (R := R) (kb640 := kb640)) (ballot_block_633_memory (mem := mem) (x1 := x1)) rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_633 hF hstack hk640 hks640 h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_662`. -/
abbrev ballot_block_662_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 662. -/
theorem ballot_block_662 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hstatic : msg.isStatic = false)
    (hvalid : isValidJumpDest (validJumpDestinations ballotBytecode) x6.toNat = true)
    (h : RD fork ballotBytecode msg g e0 662 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 x6.toNat (ballot_block_662_stack (R := R)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x2) x0) C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 662) rfl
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
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.jump d8.head hvalid
  exact ⟨_, by omega, r9⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_662_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hstatic : msg.isStatic = false)
    (hvalid : isValidJumpDest (validJumpDestinations ballotBytecode) x6.toNat = true)
    (h : RD fork ballotBytecode msg g e0 662 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 x6.toNat (ballot_block_662_stack (R := R)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x2) x0) C' := by
  obtain ⟨C, -, h⟩ := ballot_block_662 hF hstatic hvalid h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_671_taken`. -/
abbrev ballot_block_671_taken_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (2 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 671. -/
theorem ballot_block_671_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (lessThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 671 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 686 (ballot_block_671_taken_stack (x0 := x0) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 671) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (2 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  obtain ⟨C1, hC1, r5⟩ := r4.sload d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.lt d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (686 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 686) rfl rfl)
  exact ⟨_, by omega, r9⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_671_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (lessThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 671 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 686 (ballot_block_671_taken_stack (x0 := x0) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_671_taken hF hstack hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_671_fallthrough`. -/
abbrev ballot_block_671_fallthrough_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (2 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 671. -/
theorem ballot_block_671_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (lessThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) = 0)
    (h : RD fork ballotBytecode msg g e0 671 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 683 (ballot_block_671_fallthrough_stack (x0 := x0) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 671) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (2 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  obtain ⟨C1, hC1, r5⟩ := r4.sload d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.lt d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (686 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond
  exact ⟨_, by omega, r9⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_671_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (lessThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) = 0)
    (h : RD fork ballotBytecode msg g e0 671 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 683 (ballot_block_671_fallthrough_stack (x0 := x0) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_671_fallthrough hF hstack hcond h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 683. -/
theorem ballot_block_683 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 683 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 671) rfl).drop 9 683 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `ballot_block_686`. -/
abbrev ballot_block_686_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {x3 : U256} {R : List U256} {kb695 : ByteArray} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (((x0 * (2 : U256)) + (keccak kb695)) + (1 : U256)))) :: (st.getStorage msg.currentTarget (U256.toBeBytes ((x0 * (2 : U256)) + (keccak kb695)))) :: x3 :: R)

/-- Final memory for bytecode block summary `ballot_block_686`. -/
abbrev ballot_block_686_memory {mem : ByteArray} {x1 : U256} : ByteArray :=
  (writeWord mem (0 : U256) x1)

/-- Automatically generated RD summary for bytecode block at pc 686. -/
theorem ballot_block_686 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256} {kb695 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hk695 : Holds (writeWord mem (0 : U256) x1) 0 kb695)
    (hks695 : kb695.size = 32)
    (hvalid : isValidJumpDest (validJumpDestinations ballotBytecode) x3.toNat = true)
    (h : RD fork ballotBytecode msg g e0 686 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 x3.toNat (ballot_block_686_stack (msg := msg) (st := st) (x0 := x0) (x3 := x3) (R := R) (kb695 := kb695)) (ballot_block_686_memory (mem := mem) (x1 := x1)) rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 686) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.mstoreW d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (32 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.swap1 d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.swap2 d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.keccakHolds d8.head hk695 hks695 rfl
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (2 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.swap1 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.swap2 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.mul d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.add d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.dup1 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  obtain ⟨C1, hC1, r16⟩ := r15.sload d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (1 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.swap1 d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.swap2 d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.add d19.head
  have d20 := d19.next 1 rfl
  obtain ⟨C2, hC2, r21⟩ := r20.sload d20.head (by rd_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.swap1 d21.head
  have d22 := d21.next 1 rfl
  have r23 := r22.swap2 d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.pop d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.dup3 d24.head (by rd_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.jump d25.head hvalid
  exact ⟨_, by omega, r26⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_686_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256} {kb695 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hk695 : Holds (writeWord mem (0 : U256) x1) 0 kb695)
    (hks695 : kb695.size = 32)
    (hvalid : isValidJumpDest (validJumpDestinations ballotBytecode) x3.toNat = true)
    (h : RD fork ballotBytecode msg g e0 686 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 x3.toNat (ballot_block_686_stack (msg := msg) (st := st) (x0 := x0) (x3 := x3) (R := R) (kb695 := kb695)) (ballot_block_686_memory (mem := mem) (x1 := x1)) rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_686 hF hstack hk695 hks695 hvalid h
  exact ⟨C, h⟩

end Examples.Ballot.RuntimeBlocks
