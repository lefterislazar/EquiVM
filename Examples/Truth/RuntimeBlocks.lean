import Reasoning.Reach
import Reasoning.Memory
import Reasoning.JumpDest
import Examples.Truth.Bytecode

namespace Examples.Truth.RuntimeBlocks

open EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `truth_block_0_taken`. -/
abbrev truth_block_0_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Final memory for bytecode block summary `truth_block_0_taken`. -/
abbrev truth_block_0_taken_memory {mem : ByteArray} : ByteArray :=
  (writeWord mem (64 : U256) (128 : U256))

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem truth_block_0_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork truthBytecode msg g e0 0 R mem rdata st C)
    : RD fork truthBytecode msg g e0 14 (truth_block_0_taken_stack (msg := msg) (R := R)) (truth_block_0_taken_memory (mem := mem)) rdata st (C + (30 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have d0 := Examples.Truth.Bytecode.decodes_code hF (t := 0) rfl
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
  have r7 := r6.push1 (14 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.jumpiT d7.head hcond (Examples.Truth.Bytecode.jumpdest_code (t := 14) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem truth_block_0_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork truthBytecode msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork truthBytecode msg g e0 14 (truth_block_0_taken_stack (msg := msg) (R := R)) (truth_block_0_taken_memory (mem := mem)) rdata st C' := by
  exact RD.pack (truth_block_0_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `truth_block_0_fallthrough`. -/
abbrev truth_block_0_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Final memory for bytecode block summary `truth_block_0_fallthrough`. -/
abbrev truth_block_0_fallthrough_memory {mem : ByteArray} : ByteArray :=
  (writeWord mem (64 : U256) (128 : U256))

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem truth_block_0_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork truthBytecode msg g e0 0 R mem rdata st C)
    : RD fork truthBytecode msg g e0 11 (truth_block_0_fallthrough_stack (msg := msg) (R := R)) (truth_block_0_fallthrough_memory (mem := mem)) rdata st (C + (30 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have d0 := Examples.Truth.Bytecode.decodes_code hF (t := 0) rfl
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
  have r7 := r6.push1 (14 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.jumpiNT d7.head hcond
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem truth_block_0_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork truthBytecode msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork truthBytecode msg g e0 11 (truth_block_0_fallthrough_stack (msg := msg) (R := R)) (truth_block_0_fallthrough_memory (mem := mem)) rdata st C' := by
  exact RD.pack (truth_block_0_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 11. -/
theorem truth_block_11 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork truthBytecode msg g e0 11 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.Truth.Bytecode.decodes_code hF (t := 0) rfl).drop 8 11 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `truth_block_14_taken`. -/
abbrev truth_block_14_taken_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 14. -/
theorem truth_block_14_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) ≠ 0)
    (h : RD fork truthBytecode msg g e0 14 (x0 :: R) mem rdata st C)
    : RD fork truthBytecode msg g e0 38 (truth_block_14_taken_stack (R := R)) mem rdata st (C + (24)) := by
  have r0 := h
  have d0 := Examples.Truth.Bytecode.decodes_code hF (t := 14) rfl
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
  have r6 := r5.push1 (38 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.Truth.Bytecode.jumpdest_code (t := 38) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem truth_block_14_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) ≠ 0)
    (h : RD fork truthBytecode msg g e0 14 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork truthBytecode msg g e0 38 (truth_block_14_taken_stack (R := R)) mem rdata st C' := by
  exact RD.pack (truth_block_14_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `truth_block_14_fallthrough`. -/
abbrev truth_block_14_fallthrough_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 14. -/
theorem truth_block_14_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) = 0)
    (h : RD fork truthBytecode msg g e0 14 (x0 :: R) mem rdata st C)
    : RD fork truthBytecode msg g e0 23 (truth_block_14_fallthrough_stack (R := R)) mem rdata st (C + (24)) := by
  have r0 := h
  have d0 := Examples.Truth.Bytecode.decodes_code hF (t := 14) rfl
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
  have r6 := r5.push1 (38 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem truth_block_14_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) = 0)
    (h : RD fork truthBytecode msg g e0 14 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork truthBytecode msg g e0 23 (truth_block_14_fallthrough_stack (R := R)) mem rdata st C' := by
  exact RD.pack (truth_block_14_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `truth_block_23_taken`. -/
abbrev truth_block_23_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((bitwiseShr (224 : U256) (loadWord msg.data 0 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 23. -/
theorem truth_block_23_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2661241298 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) ≠ 0)
    (h : RD fork truthBytecode msg g e0 23 R mem rdata st C)
    : RD fork truthBytecode msg g e0 42 (truth_block_23_taken_stack (msg := msg) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := (Examples.Truth.Bytecode.decodes_code hF (t := 14) rfl).drop 7 23 rfl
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
  have r6 := r5.push4 (2661241298 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 5 rfl
  have r7 := r6.eq d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (42 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.jumpiT d8.head hcond (Examples.Truth.Bytecode.jumpdest_code (t := 42) rfl rfl)
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem truth_block_23_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2661241298 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) ≠ 0)
    (h : RD fork truthBytecode msg g e0 23 R mem rdata st C)
    : ∃ (C' : Nat), RD fork truthBytecode msg g e0 42 (truth_block_23_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (truth_block_23_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `truth_block_23_fallthrough`. -/
abbrev truth_block_23_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((bitwiseShr (224 : U256) (loadWord msg.data 0 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 23. -/
theorem truth_block_23_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2661241298 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) = 0)
    (h : RD fork truthBytecode msg g e0 23 R mem rdata st C)
    : RD fork truthBytecode msg g e0 38 (truth_block_23_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := (Examples.Truth.Bytecode.decodes_code hF (t := 14) rfl).drop 7 23 rfl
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
  have r6 := r5.push4 (2661241298 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 5 rfl
  have r7 := r6.eq d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (42 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.jumpiNT d8.head hcond
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem truth_block_23_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2661241298 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) = 0)
    (h : RD fork truthBytecode msg g e0 23 R mem rdata st C)
    : ∃ (C' : Nat), RD fork truthBytecode msg g e0 38 (truth_block_23_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (truth_block_23_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 38. -/
theorem truth_block_38 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork truthBytecode msg g e0 38 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.Truth.Bytecode.decodes_code hF (t := 38) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head

/-- Final stack for bytecode block summary `truth_block_42`. -/
abbrev truth_block_42_stack {R : List U256} : List U256 :=
  ((48 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 42. -/
theorem truth_block_42 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork truthBytecode msg g e0 42 R mem rdata st C)
    : RD fork truthBytecode msg g e0 68 (truth_block_42_stack (R := R)) mem rdata st (C + (15)) := by
  have r0 := h
  have d0 := Examples.Truth.Bytecode.decodes_code hF (t := 42) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (48 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (68 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.jump d3.head (Examples.Truth.Bytecode.jumpdest_code (t := 68) rfl rfl)
  exact RD.normalizeCounters r4 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem truth_block_42_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork truthBytecode msg g e0 42 R mem rdata st C)
    : ∃ (C' : Nat), RD fork truthBytecode msg g e0 68 (truth_block_42_stack (R := R)) mem rdata st C' := by
  exact RD.pack (truth_block_42 hF hstack h)

/-- Final stack for bytecode block summary `truth_block_48`. -/
abbrev truth_block_48_stack {x0 : U256} {R : List U256} {m51 : U256} : List U256 :=
  (m51 :: x0 :: (59 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 48. -/
theorem truth_block_48 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m51 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm51 : Holds mem 64 (wordBytes m51))
    (h : RD fork truthBytecode msg g e0 48 (x0 :: R) mem rdata st C)
    : RD fork truthBytecode msg g e0 100 (truth_block_48_stack (x0 := x0) (R := R) (m51 := m51)) mem rdata st (C + (27)) := by
  have r0 := h
  have d0 := Examples.Truth.Bytecode.decodes_code hF (t := 48) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm51
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (59 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.swap2 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (100 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.jump d7.head (Examples.Truth.Bytecode.jumpdest_code (t := 100) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem truth_block_48_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m51 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm51 : Holds mem 64 (wordBytes m51))
    (h : RD fork truthBytecode msg g e0 48 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork truthBytecode msg g e0 100 (truth_block_48_stack (x0 := x0) (R := R) (m51 := m51)) mem rdata st C' := by
  exact RD.pack (truth_block_48 hF hstack hm51 h)

/-- Automatically generated RD summary for bytecode block at pc 59. -/
theorem truth_block_59 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m62 : U256} {out : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hm62 : Holds mem 64 (wordBytes m62))
    (hret : Holds mem m62.toNat out)
    (hretsize : out.size = (x0 - m62).toNat)
    (h : RD fork truthBytecode msg g e0 59 (x0 :: R) mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have d0 := Examples.Truth.Bytecode.decodes_code hF (t := 59) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm62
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

/-- Final stack for bytecode block summary `truth_block_68`. -/
abbrev truth_block_68_stack {R : List U256} : List U256 :=
  ((1 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 68. -/
theorem truth_block_68 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations truthBytecode) x0.toNat = true)
    (h : RD fork truthBytecode msg g e0 68 (x0 :: R) mem rdata st C)
    : RD fork truthBytecode msg g e0 x0.toNat (truth_block_68_stack (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.Truth.Bytecode.decodes_code hF (t := 68) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (1 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.jump d6.head hvalid
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem truth_block_68_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations truthBytecode) x0.toNat = true)
    (h : RD fork truthBytecode msg g e0 68 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork truthBytecode msg g e0 x0.toNat (truth_block_68_stack (R := R)) mem rdata st C' := by
  exact RD.pack (truth_block_68 hF hstack hvalid h)

/-- Final stack for bytecode block summary `truth_block_76`. -/
abbrev truth_block_76_stack {x0 : U256} {R : List U256} : List U256 :=
  ((isZero (isZero x0)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 76. -/
theorem truth_block_76 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations truthBytecode) x1.toNat = true)
    (h : RD fork truthBytecode msg g e0 76 (x0 :: x1 :: R) mem rdata st C)
    : RD fork truthBytecode msg g e0 x1.toNat (truth_block_76_stack (x0 := x0) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := Examples.Truth.Bytecode.decodes_code hF (t := 76) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.swap2 d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.pop d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.jump d10.head hvalid
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem truth_block_76_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations truthBytecode) x1.toNat = true)
    (h : RD fork truthBytecode msg g e0 76 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork truthBytecode msg g e0 x1.toNat (truth_block_76_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (truth_block_76 hF hstack hvalid h)

/-- Final stack for bytecode block summary `truth_block_87`. -/
abbrev truth_block_87_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (94 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 87. -/
theorem truth_block_87 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork truthBytecode msg g e0 87 (x0 :: R) mem rdata st C)
    : RD fork truthBytecode msg g e0 76 (truth_block_87_stack (x0 := x0) (R := R)) mem rdata st (C + (18)) := by
  have r0 := h
  have d0 := Examples.Truth.Bytecode.decodes_code hF (t := 87) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (94 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (76 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.jump d4.head (Examples.Truth.Bytecode.jumpdest_code (t := 76) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem truth_block_87_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork truthBytecode msg g e0 87 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork truthBytecode msg g e0 76 (truth_block_87_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (truth_block_87 hF hstack h)

/-- Final stack for bytecode block summary `truth_block_94`. -/
abbrev truth_block_94_stack {R : List U256} : List U256 :=
  R

/-- Final memory for bytecode block summary `truth_block_94`. -/
abbrev truth_block_94_memory {mem : ByteArray} {x0 : U256} {x2 : U256} : ByteArray :=
  (writeWord mem x2 x0)

/-- Automatically generated RD summary for bytecode block at pc 94. -/
theorem truth_block_94 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations truthBytecode) x3.toNat = true)
    (h : RD fork truthBytecode msg g e0 94 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork truthBytecode msg g e0 x3.toNat (truth_block_94_stack (R := R)) (truth_block_94_memory (mem := mem) (x0 := x0) (x2 := x2)) rdata st (C + (19 + growCost mem [(x2, 32)])) := by
  have r0 := h
  have d0 := Examples.Truth.Bytecode.decodes_code hF (t := 94) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.mstoreW d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.jump d5.head hvalid
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem truth_block_94_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations truthBytecode) x3.toNat = true)
    (h : RD fork truthBytecode msg g e0 94 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork truthBytecode msg g e0 x3.toNat (truth_block_94_stack (R := R)) (truth_block_94_memory (mem := mem) (x0 := x0) (x2 := x2)) rdata st C' := by
  exact RD.pack (truth_block_94 hF hstack hvalid h)

/-- Final stack for bytecode block summary `truth_block_100`. -/
abbrev truth_block_100_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  (x1 :: (x0 + (0 : U256)) :: (117 : U256) :: (x0 + (32 : U256)) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 100. -/
theorem truth_block_100 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork truthBytecode msg g e0 100 (x0 :: x1 :: R) mem rdata st C)
    : RD fork truthBytecode msg g e0 87 (truth_block_100_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (42)) := by
  have r0 := h
  have d0 := Examples.Truth.Bytecode.decodes_code hF (t := 100) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (32 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (117 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push0 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup4 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (87 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.jump d13.head (Examples.Truth.Bytecode.jumpdest_code (t := 87) rfl rfl)
  exact RD.normalizeCounters r14 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem truth_block_100_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork truthBytecode msg g e0 100 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork truthBytecode msg g e0 87 (truth_block_100_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (truth_block_100 hF hstack h)

/-- Final stack for bytecode block summary `truth_block_117`. -/
abbrev truth_block_117_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 117. -/
theorem truth_block_117 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations truthBytecode) x3.toNat = true)
    (h : RD fork truthBytecode msg g e0 117 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork truthBytecode msg g e0 x3.toNat (truth_block_117_stack (x0 := x0) (R := R)) mem rdata st (C + (19)) := by
  have r0 := h
  have d0 := Examples.Truth.Bytecode.decodes_code hF (t := 117) rfl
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
theorem truth_block_117_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations truthBytecode) x3.toNat = true)
    (h : RD fork truthBytecode msg g e0 117 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork truthBytecode msg g e0 x3.toNat (truth_block_117_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (truth_block_117 hF hvalid h)

end Examples.Truth.RuntimeBlocks
