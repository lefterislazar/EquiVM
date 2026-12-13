import Reasoning.Reach
import Reasoning.Memory
import Reasoning.JumpDest
import Examples.Caller.Bytecode

namespace Examples.Caller.RuntimeBlocks

open EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `caller_block_0_taken`. -/
abbrev caller_block_0_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Final memory for bytecode block summary `caller_block_0_taken`. -/
abbrev caller_block_0_taken_memory {mem : ByteArray} : ByteArray :=
  (writeWord mem (64 : U256) (128 : U256))

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem caller_block_0_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork callerBytecode msg g e0 0 R mem rdata st C)
    : RD fork callerBytecode msg g e0 15 (caller_block_0_taken_stack (msg := msg) (R := R)) (caller_block_0_taken_memory (mem := mem)) rdata st (C + (30 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 0) rfl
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
  have r8 := r7.jumpiT d7.head hcond (Examples.Caller.Bytecode.jumpdest_code (t := 15) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_0_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork callerBytecode msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 15 (caller_block_0_taken_stack (msg := msg) (R := R)) (caller_block_0_taken_memory (mem := mem)) rdata st C' := by
  exact RD.pack (caller_block_0_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `caller_block_0_fallthrough`. -/
abbrev caller_block_0_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Final memory for bytecode block summary `caller_block_0_fallthrough`. -/
abbrev caller_block_0_fallthrough_memory {mem : ByteArray} : ByteArray :=
  (writeWord mem (64 : U256) (128 : U256))

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem caller_block_0_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork callerBytecode msg g e0 0 R mem rdata st C)
    : RD fork callerBytecode msg g e0 12 (caller_block_0_fallthrough_stack (msg := msg) (R := R)) (caller_block_0_fallthrough_memory (mem := mem)) rdata st (C + (30 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 0) rfl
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
theorem caller_block_0_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork callerBytecode msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 12 (caller_block_0_fallthrough_stack (msg := msg) (R := R)) (caller_block_0_fallthrough_memory (mem := mem)) rdata st C' := by
  exact RD.pack (caller_block_0_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 12. -/
theorem caller_block_12 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 12 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.Caller.Bytecode.decodes_code hF (t := 0) rfl).drop 8 12 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `caller_block_15_taken`. -/
abbrev caller_block_15_taken_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 15. -/
theorem caller_block_15_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) ≠ 0)
    (h : RD fork callerBytecode msg g e0 15 (x0 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 41 (caller_block_15_taken_stack (R := R)) mem rdata st (C + (24)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 15) rfl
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
  have r6 := r5.push2 (41 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.Caller.Bytecode.jumpdest_code (t := 41) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_15_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) ≠ 0)
    (h : RD fork callerBytecode msg g e0 15 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 41 (caller_block_15_taken_stack (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_15_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `caller_block_15_fallthrough`. -/
abbrev caller_block_15_fallthrough_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 15. -/
theorem caller_block_15_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) = 0)
    (h : RD fork callerBytecode msg g e0 15 (x0 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 25 (caller_block_15_fallthrough_stack (R := R)) mem rdata st (C + (24)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 15) rfl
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
  have r6 := r5.push2 (41 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_15_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) = 0)
    (h : RD fork callerBytecode msg g e0 15 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 25 (caller_block_15_fallthrough_stack (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_15_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `caller_block_25_taken`. -/
abbrev caller_block_25_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((bitwiseShr (224 : U256) (loadWord msg.data 0 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 25. -/
theorem caller_block_25_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (941609360 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) ≠ 0)
    (h : RD fork callerBytecode msg g e0 25 R mem rdata st C)
    : RD fork callerBytecode msg g e0 45 (caller_block_25_taken_stack (msg := msg) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := (Examples.Caller.Bytecode.decodes_code hF (t := 15) rfl).drop 7 25 rfl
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
  have r6 := r5.push4 (941609360 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 5 rfl
  have r7 := r6.eq d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (45 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (Examples.Caller.Bytecode.jumpdest_code (t := 45) rfl rfl)
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_25_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (941609360 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) ≠ 0)
    (h : RD fork callerBytecode msg g e0 25 R mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 45 (caller_block_25_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_25_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `caller_block_25_fallthrough`. -/
abbrev caller_block_25_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((bitwiseShr (224 : U256) (loadWord msg.data 0 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 25. -/
theorem caller_block_25_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (941609360 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) = 0)
    (h : RD fork callerBytecode msg g e0 25 R mem rdata st C)
    : RD fork callerBytecode msg g e0 41 (caller_block_25_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := (Examples.Caller.Bytecode.decodes_code hF (t := 15) rfl).drop 7 25 rfl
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
  have r6 := r5.push4 (941609360 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 5 rfl
  have r7 := r6.eq d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (45 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_25_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (941609360 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) = 0)
    (h : RD fork callerBytecode msg g e0 25 R mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 41 (caller_block_25_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_25_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 41. -/
theorem caller_block_41 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 41 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 41) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head

/-- Final stack for bytecode block summary `caller_block_45`. -/
abbrev caller_block_45_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((4 : U256) :: ((4 : U256) + ((BitVec.ofNat 256 msg.data.size) - (4 : U256))) :: (66 : U256) :: (71 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 45. -/
theorem caller_block_45 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 45 R mem rdata st C)
    : RD fork callerBytecode msg g e0 348 (caller_block_45_stack (msg := msg) (R := R)) mem rdata st (C + (44)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 45) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (71 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push1 (4 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup1 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.calldatasize d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.dup2 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (66 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.swap2 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.swap1 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (348 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jump d13.head (Examples.Caller.Bytecode.jumpdest_code (t := 348) rfl rfl)
  exact RD.normalizeCounters r14 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_45_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 45 R mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 348 (caller_block_45_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_45 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 66. -/
theorem caller_block_66 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 66 R mem rdata st C)
    : RD fork callerBytecode msg g e0 73 R mem rdata st (C + (12)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 66) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (73 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.Caller.Bytecode.jumpdest_code (t := 73) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_66_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 66 R mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 73 R mem rdata st C' := by
  exact RD.pack (caller_block_66 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 71. -/
theorem caller_block_71 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork callerBytecode msg g e0 71 R mem rdata st C)
    : RDret fork msg e0 st .empty := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 71) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  exact r1.stop d1.head

/-- Final stack for bytecode block summary `caller_block_73`. -/
abbrev caller_block_73_stack {x0 : U256} {x1 : U256} {R : List U256} {m105 : U256} : List U256 :=
  (((4 : U256) + m105) :: x0 :: (130 : U256) :: (1143701499 : U256) :: (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x1) :: x0 :: x1 :: R)

/-- Final memory for bytecode block summary `caller_block_73`. -/
abbrev caller_block_73_memory {mem : ByteArray} {m105 : U256} : ByteArray :=
  (writeWord mem m105 (bitwiseShl (224 : U256) (bitwiseAnd (4294967295 : U256) (1143701499 : U256))))

/-- Automatically generated RD summary for bytecode block at pc 73. -/
theorem caller_block_73 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {m105 : U256}
    (hstack : R.length + 8 ≤ 1024)
    (hm105 : Holds mem 64 (wordBytes m105))
    (h : RD fork callerBytecode msg g e0 73 (x0 :: x1 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 425 (caller_block_73_stack (x0 := x0) (x1 := x1) (R := R) (m105 := m105)) (caller_block_73_memory (mem := mem) (m105 := m105)) rdata st (C + (69 + growCost mem [(m105, 32)])) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 73) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 21 rfl
  have r4 := r3.and d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push4 (1143701499 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 5 rfl
  have r6 := r5.dup3 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (64 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.mloadHolds d7.head hm105
  have d8 := d7.next 1 rfl
  have r9 := r8.dup3 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push4 (4294967295 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 5 rfl
  have r11 := r10.and d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (224 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.shl d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.dup2 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.mstoreW d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (4 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.add d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (130 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.swap2 d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.swap1 d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.push2 (425 : U256) d20.head d20.data (by rd_ov)
  have d21 := d20.next 3 rfl
  have r22 := r21.jump d21.head (Examples.Caller.Bytecode.jumpdest_code (t := 425) rfl rfl)
  exact RD.normalizeCounters r22 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_73_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {m105 : U256}
    (hstack : R.length + 8 ≤ 1024)
    (hm105 : Holds mem 64 (wordBytes m105))
    (h : RD fork callerBytecode msg g e0 73 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 425 (caller_block_73_stack (x0 := x0) (x1 := x1) (R := R) (m105 := m105)) (caller_block_73_memory (mem := mem) (m105 := m105)) rdata st C' := by
  exact RD.pack (caller_block_73 hF hstack hm105 h)

/-- Final stack for bytecode block summary `caller_block_130`. -/
abbrev caller_block_130_stack {g : Nat} {C : Nat} {x0 : U256} {x1 : U256} {x2 : U256} {R : List U256} {m135 : U256} : List U256 :=
  ((BitVec.ofNat 256 (g - (C + (27) + 2))) :: x2 :: (0 : U256) :: m135 :: (x0 - m135) :: m135 :: (32 : U256) :: x0 :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 130. -/
theorem caller_block_130 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256} {m135 : U256}
    (hstack : R.length + 10 ≤ 1024)
    (hm135 : Holds mem 64 (wordBytes m135))
    (h : RD fork callerBytecode msg g e0 130 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 143 (caller_block_130_stack (g := g) (C := C) (x0 := x0) (x1 := x1) (x2 := x2) (R := R) (m135 := m135)) mem rdata st (C + (29)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 130) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (32 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (64 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.mloadHolds d3.head hm135
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup4 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.sub d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push0 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup8 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := (RD.normalizeCounters (C' := C + (27)) r10 (by omega)).gas d10.head (by rd_ov)
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_130_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256} {m135 : U256}
    (hstack : R.length + 10 ≤ 1024)
    (hm135 : Holds mem 64 (wordBytes m135))
    (h : RD fork callerBytecode msg g e0 130 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 143 (caller_block_130_stack (g := g) (C := C) (x0 := x0) (x1 := x1) (x2 := x2) (R := R) (m135 := m135)) mem rdata st C' := by
  exact RD.pack (caller_block_130 hF hstack hm135 h)

/- Unsupported instruction boundary at pc 143: call (0xf1). No RD transition is asserted. Summaries resume at pc 144 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `caller_block_144_taken`. -/
abbrev caller_block_144_taken_stack {x0 : U256} {R : List U256} : List U256 :=
  ((isZero x0) :: R)

/-- Automatically generated RD summary for bytecode block at pc 144. -/
theorem caller_block_144_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero (isZero x0)) ≠ 0)
    (h : RD fork callerBytecode msg g e0 144 (x0 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 158 (caller_block_144_taken_stack (x0 := x0) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.Caller.Bytecode.decodes_code hF (t := 130) rfl).drop 12 144 rfl
  have r1 := r0.iszero d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (158 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.Caller.Bytecode.jumpdest_code (t := 158) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_144_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero (isZero x0)) ≠ 0)
    (h : RD fork callerBytecode msg g e0 144 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 158 (caller_block_144_taken_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_144_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `caller_block_144_fallthrough`. -/
abbrev caller_block_144_fallthrough_stack {x0 : U256} {R : List U256} : List U256 :=
  ((isZero x0) :: R)

/-- Automatically generated RD summary for bytecode block at pc 144. -/
theorem caller_block_144_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero (isZero x0)) = 0)
    (h : RD fork callerBytecode msg g e0 144 (x0 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 151 (caller_block_144_fallthrough_stack (x0 := x0) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.Caller.Bytecode.decodes_code hF (t := 130) rfl).drop 12 144 rfl
  have r1 := r0.iszero d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (158 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_144_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero (isZero x0)) = 0)
    (h : RD fork callerBytecode msg g e0 144 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 151 (caller_block_144_fallthrough_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_144_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 151. -/
theorem caller_block_151 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hguard154 : 0 + (BitVec.ofNat 256 rdata.size).toNat ≤ rdata.size)
    (h : RD fork callerBytecode msg g e0 151 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.Caller.Bytecode.decodes_code hF (t := 130) rfl).drop 17 151 rfl
  have r1 := r0.returndatasize d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genReturndatacopy r3 d3.head hguard154
  have d4 := d3.next 1 rfl
  have r5 := r4.returndatasize d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push0 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  exact RD.genRev r6 d6.head

/-- Final stack for bytecode block summary `caller_block_158`. -/
abbrev caller_block_158_stack {rdata : ByteArray} {R : List U256} {m165 : U256} : List U256 :=
  (m165 :: (m165 + (BitVec.ofNat 256 rdata.size)) :: (194 : U256) :: R)

/-- Final memory for bytecode block summary `caller_block_158`. -/
abbrev caller_block_158_memory {mem : ByteArray} {rdata : ByteArray} {m165 : U256} : ByteArray :=
  (writeWord mem (64 : U256) (m165 + (bitwiseAnd ((BitVec.ofNat 256 rdata.size) + (31 : U256)) (bitwiseNot (31 : U256)))))

/-- Automatically generated RD summary for bytecode block at pc 158. -/
theorem caller_block_158 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256} {m165 : U256}
    (hstack : R.length + 5 ≤ 1024)
    (hm165 : Holds mem 64 (wordBytes m165))
    (h : RD fork callerBytecode msg g e0 158 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 470 (caller_block_158_stack (rdata := rdata) (R := R) (m165 := m165)) (caller_block_158_memory (mem := mem) (rdata := rdata) (m165 := m165)) rdata st (C + (81 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 158) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (64 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.mloadHolds d6.head hm165
  have d7 := d6.next 1 rfl
  have r8 := r7.returndatasize d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (31 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.not d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (31 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.dup3 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.add d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.and d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.dup3 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.add d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.dup1 d16.head (by rd_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (64 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.mstoreW d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.pop d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.dup2 d20.head (by rd_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.add d21.head
  have d22 := d21.next 1 rfl
  have r23 := r22.swap1 d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.push2 (194 : U256) d23.head d23.data (by rd_ov)
  have d24 := d23.next 3 rfl
  have r25 := r24.swap2 d24.head
  have d25 := d24.next 1 rfl
  have r26 := r25.swap1 d25.head
  have d26 := d25.next 1 rfl
  have r27 := r26.push2 (470 : U256) d26.head d26.data (by rd_ov)
  have d27 := d26.next 3 rfl
  have r28 := r27.jump d27.head (Examples.Caller.Bytecode.jumpdest_code (t := 470) rfl rfl)
  exact RD.normalizeCounters r28 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_158_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256} {m165 : U256}
    (hstack : R.length + 5 ≤ 1024)
    (hm165 : Holds mem 64 (wordBytes m165))
    (h : RD fork callerBytecode msg g e0 158 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 470 (caller_block_158_stack (rdata := rdata) (R := R) (m165 := m165)) (caller_block_158_memory (mem := mem) (rdata := rdata) (m165 := m165)) rdata st C' := by
  exact RD.pack (caller_block_158 hF hstack hm165 h)

/-- Final stack for bytecode block summary `caller_block_194`. -/
abbrev caller_block_194_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 194. -/
theorem caller_block_194 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hvalid : isValidJumpDest (validJumpDestinations callerBytecode) x3.toNat = true)
    (h : RD fork callerBytecode msg g e0 194 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork callerBytecode msg g e0 x3.toNat (caller_block_194_stack (R := R)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes (0 : U256)) x0) C' := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 194) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  obtain ⟨C1, hC1, r5⟩ := r4.sstore d4.head hstatic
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
theorem caller_block_194_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hvalid : isValidJumpDest (validJumpDestinations callerBytecode) x3.toNat = true)
    (h : RD fork callerBytecode msg g e0 194 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 x3.toNat (caller_block_194_stack (R := R)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes (0 : U256)) x0) C' := by
  obtain ⟨C, -, h⟩ := caller_block_194 hF hstack hstatic hvalid h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 203. -/
theorem caller_block_203 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 203 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 203) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head

/-- Final stack for bytecode block summary `caller_block_207`. -/
abbrev caller_block_207_stack {x0 : U256} {R : List U256} : List U256 :=
  ((bitwiseAnd x0 (0xffffffffffffffffffffffffffffffffffffffff : U256)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 207. -/
theorem caller_block_207 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations callerBytecode) x1.toNat = true)
    (h : RD fork callerBytecode msg g e0 207 (x0 :: x1 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 x1.toNat (caller_block_207_stack (x0 := x0) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 207) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 21 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.and d4.head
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
theorem caller_block_207_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations callerBytecode) x1.toNat = true)
    (h : RD fork callerBytecode msg g e0 207 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 x1.toNat (caller_block_207_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_207 hF hstack hvalid h)

/-- Final stack for bytecode block summary `caller_block_238`. -/
abbrev caller_block_238_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (248 : U256) :: (0 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 238. -/
theorem caller_block_238 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 238 (x0 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 207 (caller_block_238_stack (x0 := x0) (R := R)) mem rdata st (C + (20)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 238) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (248 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (207 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jump d5.head (Examples.Caller.Bytecode.jumpdest_code (t := 207) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_238_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 238 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 207 (caller_block_238_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_238 hF hstack h)

/-- Final stack for bytecode block summary `caller_block_248`. -/
abbrev caller_block_248_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 248. -/
theorem caller_block_248 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations callerBytecode) x3.toNat = true)
    (h : RD fork callerBytecode msg g e0 248 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 x3.toNat (caller_block_248_stack (x0 := x0) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 248) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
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
theorem caller_block_248_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations callerBytecode) x3.toNat = true)
    (h : RD fork callerBytecode msg g e0 248 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 x3.toNat (caller_block_248_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_248 hF hvalid h)

/-- Final stack for bytecode block summary `caller_block_255`. -/
abbrev caller_block_255_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (264 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 255. -/
theorem caller_block_255 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 255 (x0 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 238 (caller_block_255_stack (x0 := x0) (R := R)) mem rdata st (C + (18)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 255) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (264 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (238 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Examples.Caller.Bytecode.jumpdest_code (t := 238) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_255_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 255 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 238 (caller_block_255_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_255 hF hstack h)

/-- Final stack for bytecode block summary `caller_block_264_taken`. -/
abbrev caller_block_264_taken_stack {x1 : U256} {R : List U256} : List U256 :=
  (x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 264. -/
theorem caller_block_264_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal x1 x0) ≠ 0)
    (h : RD fork callerBytecode msg g e0 264 (x0 :: x1 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 274 (caller_block_264_taken_stack (x1 := x1) (R := R)) mem rdata st (C + (20)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 264) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (274 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.Caller.Bytecode.jumpdest_code (t := 274) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_264_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal x1 x0) ≠ 0)
    (h : RD fork callerBytecode msg g e0 264 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 274 (caller_block_264_taken_stack (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_264_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `caller_block_264_fallthrough`. -/
abbrev caller_block_264_fallthrough_stack {x1 : U256} {R : List U256} : List U256 :=
  (x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 264. -/
theorem caller_block_264_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal x1 x0) = 0)
    (h : RD fork callerBytecode msg g e0 264 (x0 :: x1 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 271 (caller_block_264_fallthrough_stack (x1 := x1) (R := R)) mem rdata st (C + (20)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 264) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (274 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_264_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal x1 x0) = 0)
    (h : RD fork callerBytecode msg g e0 264 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 271 (caller_block_264_fallthrough_stack (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_264_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 271. -/
theorem caller_block_271 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 271 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.Caller.Bytecode.decodes_code hF (t := 264) rfl).drop 5 271 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `caller_block_274`. -/
abbrev caller_block_274_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 274. -/
theorem caller_block_274 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations callerBytecode) x1.toNat = true)
    (h : RD fork callerBytecode msg g e0 274 (x0 :: x1 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 x1.toNat (caller_block_274_stack (R := R)) mem rdata st (C + (11)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 274) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.jump d2.head hvalid
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_274_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations callerBytecode) x1.toNat = true)
    (h : RD fork callerBytecode msg g e0 274 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 x1.toNat (caller_block_274_stack (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_274 hF hvalid h)

/-- Final stack for bytecode block summary `caller_block_277`. -/
abbrev caller_block_277_stack {msg : Message fork} {x0 : U256} {R : List U256} : List U256 :=
  ((loadWord msg.data x0.toNat 32) :: (291 : U256) :: (loadWord msg.data x0.toNat 32) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 277. -/
theorem caller_block_277 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 277 (x0 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 255 (caller_block_277_stack (msg := msg) (x0 := x0) (R := R)) mem rdata st (C + (31)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 277) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.calldataload d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (291 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.dup2 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (255 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jump d9.head (Examples.Caller.Bytecode.jumpdest_code (t := 255) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_277_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 277 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 255 (caller_block_277_stack (msg := msg) (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_277 hF hstack h)

/-- Final stack for bytecode block summary `caller_block_291`. -/
abbrev caller_block_291_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 291. -/
theorem caller_block_291 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations callerBytecode) x3.toNat = true)
    (h : RD fork callerBytecode msg g e0 291 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 x3.toNat (caller_block_291_stack (x0 := x0) (R := R)) mem rdata st (C + (19)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 291) rfl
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
theorem caller_block_291_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations callerBytecode) x3.toNat = true)
    (h : RD fork callerBytecode msg g e0 291 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 x3.toNat (caller_block_291_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_291 hF hvalid h)

/-- Final stack for bytecode block summary `caller_block_297`. -/
abbrev caller_block_297_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 297. -/
theorem caller_block_297 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations callerBytecode) x1.toNat = true)
    (h : RD fork callerBytecode msg g e0 297 (x0 :: x1 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 x1.toNat (caller_block_297_stack (x0 := x0) (R := R)) mem rdata st (C + (27)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 297) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap2 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.jump d8.head hvalid
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_297_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations callerBytecode) x1.toNat = true)
    (h : RD fork callerBytecode msg g e0 297 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 x1.toNat (caller_block_297_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_297 hF hstack hvalid h)

/-- Final stack for bytecode block summary `caller_block_306`. -/
abbrev caller_block_306_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (315 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 306. -/
theorem caller_block_306 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 306 (x0 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 297 (caller_block_306_stack (x0 := x0) (R := R)) mem rdata st (C + (18)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 306) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (315 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (297 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Examples.Caller.Bytecode.jumpdest_code (t := 297) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_306_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 306 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 297 (caller_block_306_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_306 hF hstack h)

/-- Final stack for bytecode block summary `caller_block_315_taken`. -/
abbrev caller_block_315_taken_stack {x1 : U256} {R : List U256} : List U256 :=
  (x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 315. -/
theorem caller_block_315_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal x1 x0) ≠ 0)
    (h : RD fork callerBytecode msg g e0 315 (x0 :: x1 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 325 (caller_block_315_taken_stack (x1 := x1) (R := R)) mem rdata st (C + (20)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 315) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (325 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.Caller.Bytecode.jumpdest_code (t := 325) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_315_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal x1 x0) ≠ 0)
    (h : RD fork callerBytecode msg g e0 315 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 325 (caller_block_315_taken_stack (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_315_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `caller_block_315_fallthrough`. -/
abbrev caller_block_315_fallthrough_stack {x1 : U256} {R : List U256} : List U256 :=
  (x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 315. -/
theorem caller_block_315_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal x1 x0) = 0)
    (h : RD fork callerBytecode msg g e0 315 (x0 :: x1 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 322 (caller_block_315_fallthrough_stack (x1 := x1) (R := R)) mem rdata st (C + (20)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 315) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (325 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_315_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal x1 x0) = 0)
    (h : RD fork callerBytecode msg g e0 315 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 322 (caller_block_315_fallthrough_stack (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_315_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 322. -/
theorem caller_block_322 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 322 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.Caller.Bytecode.decodes_code hF (t := 315) rfl).drop 5 322 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `caller_block_325`. -/
abbrev caller_block_325_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 325. -/
theorem caller_block_325 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations callerBytecode) x1.toNat = true)
    (h : RD fork callerBytecode msg g e0 325 (x0 :: x1 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 x1.toNat (caller_block_325_stack (R := R)) mem rdata st (C + (11)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 325) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.jump d2.head hvalid
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_325_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations callerBytecode) x1.toNat = true)
    (h : RD fork callerBytecode msg g e0 325 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 x1.toNat (caller_block_325_stack (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_325 hF hvalid h)

/-- Final stack for bytecode block summary `caller_block_328`. -/
abbrev caller_block_328_stack {msg : Message fork} {x0 : U256} {R : List U256} : List U256 :=
  ((loadWord msg.data x0.toNat 32) :: (342 : U256) :: (loadWord msg.data x0.toNat 32) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 328. -/
theorem caller_block_328 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 328 (x0 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 306 (caller_block_328_stack (msg := msg) (x0 := x0) (R := R)) mem rdata st (C + (31)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 328) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.calldataload d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (342 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.dup2 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (306 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jump d9.head (Examples.Caller.Bytecode.jumpdest_code (t := 306) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_328_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 328 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 306 (caller_block_328_stack (msg := msg) (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_328 hF hstack h)

/-- Final stack for bytecode block summary `caller_block_342`. -/
abbrev caller_block_342_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 342. -/
theorem caller_block_342 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations callerBytecode) x3.toNat = true)
    (h : RD fork callerBytecode msg g e0 342 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 x3.toNat (caller_block_342_stack (x0 := x0) (R := R)) mem rdata st (C + (19)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 342) rfl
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
theorem caller_block_342_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations callerBytecode) x3.toNat = true)
    (h : RD fork callerBytecode msg g e0 342 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 x3.toNat (caller_block_342_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_342 hF hvalid h)

/-- Final stack for bytecode block summary `caller_block_348_taken`. -/
abbrev caller_block_348_taken_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: (0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 348. -/
theorem caller_block_348_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (64 : U256))) ≠ 0)
    (h : RD fork callerBytecode msg g e0 348 (x0 :: x1 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 370 (caller_block_348_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (36)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 348) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (64 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.dup4 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup6 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.sub d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.slt d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.iszero d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (370 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiT d10.head hcond (Examples.Caller.Bytecode.jumpdest_code (t := 370) rfl rfl)
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_348_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (64 : U256))) ≠ 0)
    (h : RD fork callerBytecode msg g e0 348 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 370 (caller_block_348_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_348_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `caller_block_348_fallthrough`. -/
abbrev caller_block_348_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: (0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 348. -/
theorem caller_block_348_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (64 : U256))) = 0)
    (h : RD fork callerBytecode msg g e0 348 (x0 :: x1 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 362 (caller_block_348_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (36)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 348) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (64 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.dup4 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup6 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.sub d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.slt d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.iszero d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (370 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiNT d10.head hcond
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_348_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (64 : U256))) = 0)
    (h : RD fork callerBytecode msg g e0 348 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 362 (caller_block_348_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_348_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `caller_block_362`. -/
abbrev caller_block_362_stack {R : List U256} : List U256 :=
  ((369 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 362. -/
theorem caller_block_362 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 362 R mem rdata st C)
    : RD fork callerBytecode msg g e0 203 (caller_block_362_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.Caller.Bytecode.decodes_code hF (t := 348) rfl).drop 11 362 rfl
  have r1 := r0.push2 (369 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (203 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.Caller.Bytecode.jumpdest_code (t := 203) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_362_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 362 R mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 203 (caller_block_362_stack (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_362 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 369. -/
theorem caller_block_369 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork callerBytecode msg g e0 369 R mem rdata st C)
    : RD fork callerBytecode msg g e0 370 R mem rdata st (C + (1)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 369) rfl
  have r1 := r0.jumpdest d0.head
  exact RD.normalizeCounters r1 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_369_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork callerBytecode msg g e0 369 R mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 370 R mem rdata st C' := by
  exact RD.pack (caller_block_369 hF h)

/-- Final stack for bytecode block summary `caller_block_370`. -/
abbrev caller_block_370_stack {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {R : List U256} : List U256 :=
  ((x2 + (0 : U256)) :: x3 :: (383 : U256) :: (0 : U256) :: x0 :: x1 :: x2 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 370. -/
theorem caller_block_370 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 370 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 277 (caller_block_370_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem rdata st (C + (29)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 370) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (383 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.dup6 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup3 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup7 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (277 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jump d8.head (Examples.Caller.Bytecode.jumpdest_code (t := 277) rfl rfl)
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_370_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 370 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 277 (caller_block_370_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_370 hF hstack h)

/-- Final stack for bytecode block summary `caller_block_383`. -/
abbrev caller_block_383_stack {x0 : U256} {x2 : U256} {x4 : U256} {x5 : U256} {R : List U256} : List U256 :=
  ((x4 + (32 : U256)) :: x5 :: (400 : U256) :: (32 : U256) :: x2 :: x0 :: x4 :: x5 :: R)

/-- Automatically generated RD summary for bytecode block at pc 383. -/
theorem caller_block_383 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 383 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 328 (caller_block_383_stack (x0 := x0) (x2 := x2) (x4 := x4) (x5 := x5) (R := R)) mem rdata st (C + (37)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 383) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap3 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (32 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push2 (400 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.dup6 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup3 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup7 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (328 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jump d11.head (Examples.Caller.Bytecode.jumpdest_code (t := 328) rfl rfl)
  exact RD.normalizeCounters r12 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_383_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 383 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 328 (caller_block_383_stack (x0 := x0) (x2 := x2) (x4 := x4) (x5 := x5) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_383 hF hstack h)

/-- Final stack for bytecode block summary `caller_block_400`. -/
abbrev caller_block_400_stack {x0 : U256} {x3 : U256} {R : List U256} : List U256 :=
  (x0 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 400. -/
theorem caller_block_400 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations callerBytecode) x6.toNat = true)
    (h : RD fork callerBytecode msg g e0 400 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 x6.toNat (caller_block_400_stack (x0 := x0) (x3 := x3) (R := R)) mem rdata st (C + (29)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 400) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap2 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.swap3 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.swap3 d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.pop d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.jump d9.head hvalid
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_400_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations callerBytecode) x6.toNat = true)
    (h : RD fork callerBytecode msg g e0 400 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 x6.toNat (caller_block_400_stack (x0 := x0) (x3 := x3) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_400 hF hvalid h)

/-- Final stack for bytecode block summary `caller_block_410`. -/
abbrev caller_block_410_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (419 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 410. -/
theorem caller_block_410 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 410 (x0 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 297 (caller_block_410_stack (x0 := x0) (R := R)) mem rdata st (C + (18)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 410) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (419 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (297 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Examples.Caller.Bytecode.jumpdest_code (t := 297) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_410_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 410 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 297 (caller_block_410_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_410 hF hstack h)

/-- Final stack for bytecode block summary `caller_block_419`. -/
abbrev caller_block_419_stack {R : List U256} : List U256 :=
  R

/-- Final memory for bytecode block summary `caller_block_419`. -/
abbrev caller_block_419_memory {mem : ByteArray} {x0 : U256} {x2 : U256} : ByteArray :=
  (writeWord mem x2 x0)

/-- Automatically generated RD summary for bytecode block at pc 419. -/
theorem caller_block_419 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations callerBytecode) x3.toNat = true)
    (h : RD fork callerBytecode msg g e0 419 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 x3.toNat (caller_block_419_stack (R := R)) (caller_block_419_memory (mem := mem) (x0 := x0) (x2 := x2)) rdata st (C + (19 + growCost mem [(x2, 32)])) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 419) rfl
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
theorem caller_block_419_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations callerBytecode) x3.toNat = true)
    (h : RD fork callerBytecode msg g e0 419 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 x3.toNat (caller_block_419_stack (R := R)) (caller_block_419_memory (mem := mem) (x0 := x0) (x2 := x2)) rdata st C' := by
  exact RD.pack (caller_block_419 hF hstack hvalid h)

/-- Final stack for bytecode block summary `caller_block_425`. -/
abbrev caller_block_425_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  (x1 :: (x0 + (0 : U256)) :: (444 : U256) :: (x0 + (32 : U256)) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 425. -/
theorem caller_block_425 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 425 (x0 :: x1 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 410 (caller_block_425_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (42)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 425) rfl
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
  have r8 := r7.push2 (444 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.push0 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup4 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (410 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jump d13.head (Examples.Caller.Bytecode.jumpdest_code (t := 410) rfl rfl)
  exact RD.normalizeCounters r14 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_425_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 425 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 410 (caller_block_425_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_425 hF hstack h)

/-- Final stack for bytecode block summary `caller_block_444`. -/
abbrev caller_block_444_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 444. -/
theorem caller_block_444 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations callerBytecode) x3.toNat = true)
    (h : RD fork callerBytecode msg g e0 444 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 x3.toNat (caller_block_444_stack (x0 := x0) (R := R)) mem rdata st (C + (19)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 444) rfl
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
theorem caller_block_444_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations callerBytecode) x3.toNat = true)
    (h : RD fork callerBytecode msg g e0 444 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 x3.toNat (caller_block_444_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_444 hF hvalid h)

/-- Final stack for bytecode block summary `caller_block_450`. -/
abbrev caller_block_450_stack {x0 : U256} {R : List U256} {m453 : U256} : List U256 :=
  (m453 :: (464 : U256) :: m453 :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 450. -/
theorem caller_block_450 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m453 : U256}
    (hstack : R.length + 5 ≤ 1024)
    (hm453 : Holds mem x0.toNat (wordBytes m453))
    (h : RD fork callerBytecode msg g e0 450 (x0 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 306 (caller_block_450_stack (x0 := x0) (R := R) (m453 := m453)) mem rdata st (C + (31)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 450) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.mloadHolds d3.head hm453
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (464 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.dup2 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (306 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jump d9.head (Examples.Caller.Bytecode.jumpdest_code (t := 306) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_450_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m453 : U256}
    (hstack : R.length + 5 ≤ 1024)
    (hm453 : Holds mem x0.toNat (wordBytes m453))
    (h : RD fork callerBytecode msg g e0 450 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 306 (caller_block_450_stack (x0 := x0) (R := R) (m453 := m453)) mem rdata st C' := by
  exact RD.pack (caller_block_450 hF hstack hm453 h)

/-- Final stack for bytecode block summary `caller_block_464`. -/
abbrev caller_block_464_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 464. -/
theorem caller_block_464 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations callerBytecode) x3.toNat = true)
    (h : RD fork callerBytecode msg g e0 464 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 x3.toNat (caller_block_464_stack (x0 := x0) (R := R)) mem rdata st (C + (19)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 464) rfl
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
theorem caller_block_464_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations callerBytecode) x3.toNat = true)
    (h : RD fork callerBytecode msg g e0 464 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 x3.toNat (caller_block_464_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_464 hF hvalid h)

/-- Final stack for bytecode block summary `caller_block_470_taken`. -/
abbrev caller_block_470_taken_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 470. -/
theorem caller_block_470_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) ≠ 0)
    (h : RD fork callerBytecode msg g e0 470 (x0 :: x1 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 491 (caller_block_470_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (34)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 470) rfl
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
  have r9 := r8.push2 (491 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiT d9.head hcond (Examples.Caller.Bytecode.jumpdest_code (t := 491) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_470_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) ≠ 0)
    (h : RD fork callerBytecode msg g e0 470 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 491 (caller_block_470_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_470_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `caller_block_470_fallthrough`. -/
abbrev caller_block_470_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 470. -/
theorem caller_block_470_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) = 0)
    (h : RD fork callerBytecode msg g e0 470 (x0 :: x1 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 483 (caller_block_470_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (34)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 470) rfl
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
  have r9 := r8.push2 (491 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiNT d9.head hcond
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_470_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) = 0)
    (h : RD fork callerBytecode msg g e0 470 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 483 (caller_block_470_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_470_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `caller_block_483`. -/
abbrev caller_block_483_stack {R : List U256} : List U256 :=
  ((490 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 483. -/
theorem caller_block_483 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 483 R mem rdata st C)
    : RD fork callerBytecode msg g e0 203 (caller_block_483_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.Caller.Bytecode.decodes_code hF (t := 470) rfl).drop 10 483 rfl
  have r1 := r0.push2 (490 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (203 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.Caller.Bytecode.jumpdest_code (t := 203) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_483_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 483 R mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 203 (caller_block_483_stack (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_483 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 490. -/
theorem caller_block_490 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork callerBytecode msg g e0 490 R mem rdata st C)
    : RD fork callerBytecode msg g e0 491 R mem rdata st (C + (1)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 490) rfl
  have r1 := r0.jumpdest d0.head
  exact RD.normalizeCounters r1 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_490_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork callerBytecode msg g e0 490 R mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 491 R mem rdata st C' := by
  exact RD.pack (caller_block_490 hF h)

/-- Final stack for bytecode block summary `caller_block_491`. -/
abbrev caller_block_491_stack {x0 : U256} {x1 : U256} {x2 : U256} {R : List U256} : List U256 :=
  ((x1 + (0 : U256)) :: x2 :: (504 : U256) :: (0 : U256) :: x0 :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 491. -/
theorem caller_block_491 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 491 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 450 (caller_block_491_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st (C + (29)) := by
  have r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 491) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (504 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.dup5 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup3 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup6 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (450 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jump d8.head (Examples.Caller.Bytecode.jumpdest_code (t := 450) rfl rfl)
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_491_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 491 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 450 (caller_block_491_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_491 hF hstack h)

/-- Final stack for bytecode block summary `caller_block_504`. -/
abbrev caller_block_504_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 504. -/
theorem caller_block_504 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations callerBytecode) x5.toNat = true)
    (h : RD fork callerBytecode msg g e0 504 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : RD fork callerBytecode msg g e0 x5.toNat (caller_block_504_stack (x0 := x0) (R := R)) mem rdata st (C + (26)) := by
  have r0 := h
  have r1 := r0.jumpdest (op_at hF)
  have r2 := r1.swap2 (op_at hF)
  have r3 := r2.pop (op_at hF)
  have r4 := r3.pop (op_at hF)
  have r5 := r4.swap3 (op_at hF)
  have r6 := r5.swap2 (op_at hF)
  have r7 := r6.pop (op_at hF)
  have r8 := r7.pop (op_at hF)
  have r9 := r8.jump (op_at hF) hvalid
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem caller_block_504_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations callerBytecode) x5.toNat = true)
    (h : RD fork callerBytecode msg g e0 504 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork callerBytecode msg g e0 x5.toNat (caller_block_504_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (caller_block_504 hF hvalid h)

/-- Automatically generated RD summary for bytecode block at pc 513. -/
theorem caller_block_513 (_hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork callerBytecode msg g e0 513 R mem rdata st C)
    : RDinvalid fork msg e0 := by
  have r0 := h
  exact RD.invalid r0 (by decide) (by decide +kernel)

end Examples.Caller.RuntimeBlocks
