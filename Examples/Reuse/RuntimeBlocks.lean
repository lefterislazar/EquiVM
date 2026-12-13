import Reasoning.Reach
import Reasoning.Memory
import Reasoning.JumpDest
import Examples.Reuse.Bytecode

namespace Examples.Reuse.RuntimeBlocks

open EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `c_block_0_taken`. -/
abbrev c_block_0_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Final memory for bytecode block summary `c_block_0_taken`. -/
abbrev c_block_0_taken_memory {mem : ByteArray} : ByteArray :=
  (writeWord mem (64 : U256) (128 : U256))

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem c_block_0_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork cBytecode msg g e0 0 R mem rdata st C)
    : RD fork cBytecode msg g e0 14 (c_block_0_taken_stack (msg := msg) (R := R)) (c_block_0_taken_memory (mem := mem)) rdata st (C + (30 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have d0 := Examples.Reuse.Bytecode.decodes_code hF (t := 0) rfl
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
  have r8 := r7.jumpiT d7.head hcond (Examples.Reuse.Bytecode.jumpdest_code (t := 14) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem c_block_0_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork cBytecode msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork cBytecode msg g e0 14 (c_block_0_taken_stack (msg := msg) (R := R)) (c_block_0_taken_memory (mem := mem)) rdata st C' := by
  exact RD.pack (c_block_0_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `c_block_0_fallthrough`. -/
abbrev c_block_0_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Final memory for bytecode block summary `c_block_0_fallthrough`. -/
abbrev c_block_0_fallthrough_memory {mem : ByteArray} : ByteArray :=
  (writeWord mem (64 : U256) (128 : U256))

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem c_block_0_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork cBytecode msg g e0 0 R mem rdata st C)
    : RD fork cBytecode msg g e0 11 (c_block_0_fallthrough_stack (msg := msg) (R := R)) (c_block_0_fallthrough_memory (mem := mem)) rdata st (C + (30 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have d0 := Examples.Reuse.Bytecode.decodes_code hF (t := 0) rfl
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
theorem c_block_0_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork cBytecode msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork cBytecode msg g e0 11 (c_block_0_fallthrough_stack (msg := msg) (R := R)) (c_block_0_fallthrough_memory (mem := mem)) rdata st C' := by
  exact RD.pack (c_block_0_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 11. -/
theorem c_block_11 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork cBytecode msg g e0 11 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.Reuse.Bytecode.decodes_code hF (t := 0) rfl).drop 8 11 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `c_block_14_taken`. -/
abbrev c_block_14_taken_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 14. -/
theorem c_block_14_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) ≠ 0)
    (h : RD fork cBytecode msg g e0 14 (x0 :: R) mem rdata st C)
    : RD fork cBytecode msg g e0 48 (c_block_14_taken_stack (R := R)) mem rdata st (C + (24)) := by
  have r0 := h
  have d0 := Examples.Reuse.Bytecode.decodes_code hF (t := 14) rfl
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
  have r6 := r5.push1 (48 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.Reuse.Bytecode.jumpdest_code (t := 48) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem c_block_14_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) ≠ 0)
    (h : RD fork cBytecode msg g e0 14 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork cBytecode msg g e0 48 (c_block_14_taken_stack (R := R)) mem rdata st C' := by
  exact RD.pack (c_block_14_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `c_block_14_fallthrough`. -/
abbrev c_block_14_fallthrough_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 14. -/
theorem c_block_14_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) = 0)
    (h : RD fork cBytecode msg g e0 14 (x0 :: R) mem rdata st C)
    : RD fork cBytecode msg g e0 23 (c_block_14_fallthrough_stack (R := R)) mem rdata st (C + (24)) := by
  have r0 := h
  have d0 := Examples.Reuse.Bytecode.decodes_code hF (t := 14) rfl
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
  have r6 := r5.push1 (48 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem c_block_14_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) = 0)
    (h : RD fork cBytecode msg g e0 14 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork cBytecode msg g e0 23 (c_block_14_fallthrough_stack (R := R)) mem rdata st C' := by
  exact RD.pack (c_block_14_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `c_block_23_taken`. -/
abbrev c_block_23_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((bitwiseShr (224 : U256) (loadWord msg.data 0 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 23. -/
theorem c_block_23_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (3017696395 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) ≠ 0)
    (h : RD fork cBytecode msg g e0 23 R mem rdata st C)
    : RD fork cBytecode msg g e0 52 (c_block_23_taken_stack (msg := msg) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := (Examples.Reuse.Bytecode.decodes_code hF (t := 14) rfl).drop 7 23 rfl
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
  have r6 := r5.push4 (3017696395 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 5 rfl
  have r7 := r6.eq d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (52 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.jumpiT d8.head hcond (Examples.Reuse.Bytecode.jumpdest_code (t := 52) rfl rfl)
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem c_block_23_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (3017696395 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) ≠ 0)
    (h : RD fork cBytecode msg g e0 23 R mem rdata st C)
    : ∃ (C' : Nat), RD fork cBytecode msg g e0 52 (c_block_23_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (c_block_23_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `c_block_23_fallthrough`. -/
abbrev c_block_23_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((bitwiseShr (224 : U256) (loadWord msg.data 0 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 23. -/
theorem c_block_23_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (3017696395 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) = 0)
    (h : RD fork cBytecode msg g e0 23 R mem rdata st C)
    : RD fork cBytecode msg g e0 38 (c_block_23_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := (Examples.Reuse.Bytecode.decodes_code hF (t := 14) rfl).drop 7 23 rfl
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
  have r6 := r5.push4 (3017696395 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 5 rfl
  have r7 := r6.eq d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (52 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.jumpiNT d8.head hcond
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem c_block_23_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (3017696395 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) = 0)
    (h : RD fork cBytecode msg g e0 23 R mem rdata st C)
    : ∃ (C' : Nat), RD fork cBytecode msg g e0 38 (c_block_23_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (c_block_23_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 38. -/
theorem c_block_38_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (3827312202 : U256) x0) ≠ 0)
    (h : RD fork cBytecode msg g e0 38 (x0 :: R) mem rdata st C)
    : RD fork cBytecode msg g e0 85 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.Reuse.Bytecode.decodes_code hF (t := 14) rfl).drop 16 38 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (3827312202 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (85 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.Reuse.Bytecode.jumpdest_code (t := 85) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem c_block_38_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (3827312202 : U256) x0) ≠ 0)
    (h : RD fork cBytecode msg g e0 38 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork cBytecode msg g e0 85 (x0 :: R) mem rdata st C' := by
  exact RD.pack (c_block_38_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 38. -/
theorem c_block_38_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (3827312202 : U256) x0) = 0)
    (h : RD fork cBytecode msg g e0 38 (x0 :: R) mem rdata st C)
    : RD fork cBytecode msg g e0 48 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.Reuse.Bytecode.decodes_code hF (t := 14) rfl).drop 16 38 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (3827312202 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (85 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem c_block_38_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (3827312202 : U256) x0) = 0)
    (h : RD fork cBytecode msg g e0 38 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork cBytecode msg g e0 48 (x0 :: R) mem rdata st C' := by
  exact RD.pack (c_block_38_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 48. -/
theorem c_block_48 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork cBytecode msg g e0 48 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.Reuse.Bytecode.decodes_code hF (t := 48) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head

/-- Final stack for bytecode block summary `c_block_52`. -/
abbrev c_block_52_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((4 : U256) :: (BitVec.ofNat 256 msg.data.size) :: (63 : U256) :: (67 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 52. -/
theorem c_block_52 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork cBytecode msg g e0 52 R mem rdata st C)
    : RD fork cBytecode msg g e0 139 (c_block_52_stack (msg := msg) (R := R)) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.Reuse.Bytecode.decodes_code hF (t := 52) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (67 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (63 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.calldatasize d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (4 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (139 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.jump d6.head (Examples.Reuse.Bytecode.jumpdest_code (t := 139) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem c_block_52_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork cBytecode msg g e0 52 R mem rdata st C)
    : ∃ (C' : Nat), RD fork cBytecode msg g e0 139 (c_block_52_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (c_block_52 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 63. -/
theorem c_block_63 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork cBytecode msg g e0 63 R mem rdata st C)
    : RD fork cBytecode msg g e0 102 R mem rdata st (C + (12)) := by
  have r0 := h
  have d0 := Examples.Reuse.Bytecode.decodes_code hF (t := 63) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (102 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.jump d2.head (Examples.Reuse.Bytecode.jumpdest_code (t := 102) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem c_block_63_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork cBytecode msg g e0 63 R mem rdata st C)
    : ∃ (C' : Nat), RD fork cBytecode msg g e0 102 R mem rdata st C' := by
  exact RD.pack (c_block_63 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 67. -/
theorem c_block_67 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m70 m79 : U256} {out : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hm70 : Holds mem 64 (wordBytes m70))
    (hm79 : Holds (writeWord mem m70 x0) 64 (wordBytes m79))
    (hret : Holds (writeWord mem m70 x0) m79.toNat out)
    (hretsize : out.size = (((32 : U256) + m70) - m79).toNat)
    (h : RD fork cBytecode msg g e0 67 (x0 :: R) mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have d0 := Examples.Reuse.Bytecode.decodes_code hF (t := 67) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm70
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
  have r9 := r8.push1 (64 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.mloadHolds d9.head hm79
  have d10 := d9.next 1 rfl
  have r11 := r10.dup1 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap2 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.sub d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head
  have d14 := d13.next 1 rfl
  exact r14.retHolds d14.head hret hretsize

/-- Final stack for bytecode block summary `c_block_85`. -/
abbrev c_block_85_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((4 : U256) :: (BitVec.ofNat 256 msg.data.size) :: (96 : U256) :: (100 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 85. -/
theorem c_block_85 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork cBytecode msg g e0 85 R mem rdata st C)
    : RD fork cBytecode msg g e0 139 (c_block_85_stack (msg := msg) (R := R)) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.Reuse.Bytecode.decodes_code hF (t := 85) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (100 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (96 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.calldatasize d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (4 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (139 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.jump d6.head (Examples.Reuse.Bytecode.jumpdest_code (t := 139) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem c_block_85_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork cBytecode msg g e0 85 R mem rdata st C)
    : ∃ (C' : Nat), RD fork cBytecode msg g e0 139 (c_block_85_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (c_block_85 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 96. -/
theorem c_block_96 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork cBytecode msg g e0 96 R mem rdata st C)
    : RD fork cBytecode msg g e0 127 R mem rdata st (C + (12)) := by
  have r0 := h
  have d0 := Examples.Reuse.Bytecode.decodes_code hF (t := 96) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (127 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.jump d2.head (Examples.Reuse.Bytecode.jumpdest_code (t := 127) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem c_block_96_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork cBytecode msg g e0 96 R mem rdata st C)
    : ∃ (C' : Nat), RD fork cBytecode msg g e0 127 R mem rdata st C' := by
  exact RD.pack (c_block_96 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 100. -/
theorem c_block_100 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork cBytecode msg g e0 100 R mem rdata st C)
    : RDret fork msg e0 st .empty := by
  have r0 := h
  have d0 := Examples.Reuse.Bytecode.decodes_code hF (t := 100) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  exact r1.stop d1.head

/-- Final stack for bytecode block summary `c_block_102`. -/
abbrev c_block_102_stack {x0 : U256} {R : List U256} : List U256 :=
  ((2 : U256) :: x0 :: (112 : U256) :: (0 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 102. -/
theorem c_block_102 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork cBytecode msg g e0 102 (x0 :: R) mem rdata st C)
    : RD fork cBytecode msg g e0 181 (c_block_102_stack (x0 := x0) (R := R)) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.Reuse.Bytecode.decodes_code hF (t := 102) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (112 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (2 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (181 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.jump d6.head (Examples.Reuse.Bytecode.jumpdest_code (t := 181) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem c_block_102_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork cBytecode msg g e0 102 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork cBytecode msg g e0 181 (c_block_102_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (c_block_102 hF hstack h)

/-- Final stack for bytecode block summary `c_block_112`. -/
abbrev c_block_112_stack {x0 : U256} {R : List U256} : List U256 :=
  ((1 : U256) :: x0 :: (121 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 112. -/
theorem c_block_112 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork cBytecode msg g e0 112 (x0 :: R) mem rdata st C)
    : RD fork cBytecode msg g e0 201 (c_block_112_stack (x0 := x0) (R := R)) mem rdata st (C + (21)) := by
  have r0 := h
  have d0 := Examples.Reuse.Bytecode.decodes_code hF (t := 112) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (121 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.swap1 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (1 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push1 (201 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.jump d5.head (Examples.Reuse.Bytecode.jumpdest_code (t := 201) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem c_block_112_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork cBytecode msg g e0 112 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork cBytecode msg g e0 201 (c_block_112_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (c_block_112 hF hstack h)

/-- Final stack for bytecode block summary `c_block_121`. -/
abbrev c_block_121_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 121. -/
theorem c_block_121 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations cBytecode) x3.toNat = true)
    (h : RD fork cBytecode msg g e0 121 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork cBytecode msg g e0 x3.toNat (c_block_121_stack (x0 := x0) (R := R)) mem rdata st (C + (19)) := by
  have r0 := h
  have d0 := Examples.Reuse.Bytecode.decodes_code hF (t := 121) rfl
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
theorem c_block_121_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations cBytecode) x3.toNat = true)
    (h : RD fork cBytecode msg g e0 121 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork cBytecode msg g e0 x3.toNat (c_block_121_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (c_block_121 hF hvalid h)

/-- Final stack for bytecode block summary `c_block_127`. -/
abbrev c_block_127_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (134 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 127. -/
theorem c_block_127 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork cBytecode msg g e0 127 (x0 :: R) mem rdata st C)
    : RD fork cBytecode msg g e0 102 (c_block_127_stack (x0 := x0) (R := R)) mem rdata st (C + (18)) := by
  have r0 := h
  have d0 := Examples.Reuse.Bytecode.decodes_code hF (t := 127) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (134 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (102 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.jump d4.head (Examples.Reuse.Bytecode.jumpdest_code (t := 102) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem c_block_127_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork cBytecode msg g e0 127 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork cBytecode msg g e0 102 (c_block_127_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (c_block_127 hF hstack h)

/-- Final stack for bytecode block summary `c_block_134`. -/
abbrev c_block_134_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 134. -/
theorem c_block_134 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hvalid : isValidJumpDest (validJumpDestinations cBytecode) x2.toNat = true)
    (h : RD fork cBytecode msg g e0 134 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork cBytecode msg g e0 x2.toNat (c_block_134_stack (R := R)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes (0 : U256)) x0) C' := by
  have r0 := h
  have d0 := Examples.Reuse.Bytecode.decodes_code hF (t := 134) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sstore d2.head hstatic
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.jump d4.head hvalid
  exact ⟨_, by omega, r5⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem c_block_134_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hvalid : isValidJumpDest (validJumpDestinations cBytecode) x2.toNat = true)
    (h : RD fork cBytecode msg g e0 134 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork cBytecode msg g e0 x2.toNat (c_block_134_stack (R := R)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes (0 : U256)) x0) C' := by
  obtain ⟨C, -, h⟩ := c_block_134 hF hstack hstatic hvalid h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `c_block_139_taken`. -/
abbrev c_block_139_taken_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 139. -/
theorem c_block_139_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) ≠ 0)
    (h : RD fork cBytecode msg g e0 139 (x0 :: x1 :: R) mem rdata st C)
    : RD fork cBytecode msg g e0 154 (c_block_139_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (34)) := by
  have r0 := h
  have d0 := Examples.Reuse.Bytecode.decodes_code hF (t := 139) rfl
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
  have r9 := r8.push1 (154 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.jumpiT d9.head hcond (Examples.Reuse.Bytecode.jumpdest_code (t := 154) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem c_block_139_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) ≠ 0)
    (h : RD fork cBytecode msg g e0 139 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork cBytecode msg g e0 154 (c_block_139_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (c_block_139_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `c_block_139_fallthrough`. -/
abbrev c_block_139_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 139. -/
theorem c_block_139_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) = 0)
    (h : RD fork cBytecode msg g e0 139 (x0 :: x1 :: R) mem rdata st C)
    : RD fork cBytecode msg g e0 151 (c_block_139_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (34)) := by
  have r0 := h
  have d0 := Examples.Reuse.Bytecode.decodes_code hF (t := 139) rfl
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
  have r9 := r8.push1 (154 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.jumpiNT d9.head hcond
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem c_block_139_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) = 0)
    (h : RD fork cBytecode msg g e0 139 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork cBytecode msg g e0 151 (c_block_139_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (c_block_139_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 151. -/
theorem c_block_151 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork cBytecode msg g e0 151 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.Reuse.Bytecode.decodes_code hF (t := 139) rfl).drop 10 151 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `c_block_154`. -/
abbrev c_block_154_stack {msg : Message fork} {x1 : U256} {R : List U256} : List U256 :=
  ((loadWord msg.data x1.toNat 32) :: R)

/-- Automatically generated RD summary for bytecode block at pc 154. -/
theorem c_block_154 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations cBytecode) x3.toNat = true)
    (h : RD fork cBytecode msg g e0 154 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork cBytecode msg g e0 x3.toNat (c_block_154_stack (msg := msg) (x1 := x1) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.Reuse.Bytecode.decodes_code hF (t := 154) rfl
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
theorem c_block_154_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations cBytecode) x3.toNat = true)
    (h : RD fork cBytecode msg g e0 154 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork cBytecode msg g e0 x3.toNat (c_block_154_stack (msg := msg) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (c_block_154 hF hvalid h)

/-- Automatically generated RD summary for bytecode block at pc 161. -/
theorem c_block_161 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork cBytecode msg g e0 161 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.Reuse.Bytecode.decodes_code hF (t := 161) rfl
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

/-- Final stack for bytecode block summary `c_block_181_taken`. -/
abbrev c_block_181_taken_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((x1 * x0) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 181. -/
theorem c_block_181_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (bitwiseOr (equal x1 (div (x1 * x0) x0)) (isZero x0)) ≠ 0)
    (h : RD fork cBytecode msg g e0 181 (x0 :: x1 :: R) mem rdata st C)
    : RD fork cBytecode msg g e0 121 (c_block_181_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (51)) := by
  have r0 := h
  have d0 := Examples.Reuse.Bytecode.decodes_code hF (t := 181) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.mul d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.dup3 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup3 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.div d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.dup5 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.eq d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.or d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (121 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.jumpiT d13.head hcond (Examples.Reuse.Bytecode.jumpdest_code (t := 121) rfl rfl)
  exact RD.normalizeCounters r14 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem c_block_181_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (bitwiseOr (equal x1 (div (x1 * x0) x0)) (isZero x0)) ≠ 0)
    (h : RD fork cBytecode msg g e0 181 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork cBytecode msg g e0 121 (c_block_181_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (c_block_181_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `c_block_181_fallthrough`. -/
abbrev c_block_181_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((x1 * x0) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 181. -/
theorem c_block_181_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (bitwiseOr (equal x1 (div (x1 * x0) x0)) (isZero x0)) = 0)
    (h : RD fork cBytecode msg g e0 181 (x0 :: x1 :: R) mem rdata st C)
    : RD fork cBytecode msg g e0 196 (c_block_181_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (51)) := by
  have r0 := h
  have d0 := Examples.Reuse.Bytecode.decodes_code hF (t := 181) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.mul d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.dup3 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup3 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.div d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.dup5 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.eq d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.or d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (121 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.jumpiNT d13.head hcond
  exact RD.normalizeCounters r14 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem c_block_181_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (bitwiseOr (equal x1 (div (x1 * x0) x0)) (isZero x0)) = 0)
    (h : RD fork cBytecode msg g e0 181 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork cBytecode msg g e0 196 (c_block_181_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (c_block_181_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `c_block_196`. -/
abbrev c_block_196_stack {R : List U256} : List U256 :=
  ((121 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 196. -/
theorem c_block_196 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork cBytecode msg g e0 196 R mem rdata st C)
    : RD fork cBytecode msg g e0 161 (c_block_196_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.Reuse.Bytecode.decodes_code hF (t := 181) rfl).drop 14 196 rfl
  have r1 := r0.push1 (121 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push1 (161 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.jump d2.head (Examples.Reuse.Bytecode.jumpdest_code (t := 161) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem c_block_196_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork cBytecode msg g e0 196 R mem rdata st C)
    : ∃ (C' : Nat), RD fork cBytecode msg g e0 161 (c_block_196_stack (R := R)) mem rdata st C' := by
  exact RD.pack (c_block_196 hF hstack h)

/-- Final stack for bytecode block summary `c_block_201_taken`. -/
abbrev c_block_201_taken_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((x1 + x0) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 201. -/
theorem c_block_201_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan x0 (x1 + x0))) ≠ 0)
    (h : RD fork cBytecode msg g e0 201 (x0 :: x1 :: R) mem rdata st C)
    : RD fork cBytecode msg g e0 121 (c_block_201_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (35)) := by
  have r0 := h
  have d0 := Examples.Reuse.Bytecode.decodes_code hF (t := 201) rfl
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
  have r9 := r8.push1 (121 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.jumpiT d9.head hcond (Examples.Reuse.Bytecode.jumpdest_code (t := 121) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem c_block_201_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan x0 (x1 + x0))) ≠ 0)
    (h : RD fork cBytecode msg g e0 201 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork cBytecode msg g e0 121 (c_block_201_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (c_block_201_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `c_block_201_fallthrough`. -/
abbrev c_block_201_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((x1 + x0) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 201. -/
theorem c_block_201_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan x0 (x1 + x0))) = 0)
    (h : RD fork cBytecode msg g e0 201 (x0 :: x1 :: R) mem rdata st C)
    : RD fork cBytecode msg g e0 212 (c_block_201_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (35)) := by
  have r0 := h
  have d0 := Examples.Reuse.Bytecode.decodes_code hF (t := 201) rfl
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
  have r9 := r8.push1 (121 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.jumpiNT d9.head hcond
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem c_block_201_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan x0 (x1 + x0))) = 0)
    (h : RD fork cBytecode msg g e0 201 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork cBytecode msg g e0 212 (c_block_201_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (c_block_201_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `c_block_212`. -/
abbrev c_block_212_stack {R : List U256} : List U256 :=
  ((121 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 212. -/
theorem c_block_212 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork cBytecode msg g e0 212 R mem rdata st C)
    : RD fork cBytecode msg g e0 161 (c_block_212_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.Reuse.Bytecode.decodes_code hF (t := 201) rfl).drop 10 212 rfl
  have r1 := r0.push1 (121 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push1 (161 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.jump d2.head (Examples.Reuse.Bytecode.jumpdest_code (t := 161) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem c_block_212_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork cBytecode msg g e0 212 R mem rdata st C)
    : ∃ (C' : Nat), RD fork cBytecode msg g e0 161 (c_block_212_stack (R := R)) mem rdata st C' := by
  exact RD.pack (c_block_212 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 217. -/
theorem c_block_217 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork cBytecode msg g e0 217 R mem rdata st C)
    : RDinvalid fork msg e0 := by
  have r0 := h
  have d0 := (Examples.Reuse.Bytecode.decodes_code hF (t := 201) rfl).drop 13 217 rfl
  exact RD.invalid r0 d0.data.fst d0.data.snd

end Examples.Reuse.RuntimeBlocks
