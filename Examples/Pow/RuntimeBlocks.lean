import Reasoning.Reach
import Reasoning.Memory
import Reasoning.JumpDest
import Examples.Pow.Bytecode

namespace Examples.Pow.RuntimeBlocks

open EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `pow_block_0_taken`. -/
abbrev pow_block_0_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Final memory for bytecode block summary `pow_block_0_taken`. -/
abbrev pow_block_0_taken_memory {mem : ByteArray} : ByteArray :=
  (writeWord mem (64 : U256) (128 : U256))

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem pow_block_0_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork powBytecode msg g e0 0 R mem rdata st C)
    : RD fork powBytecode msg g e0 15 (pow_block_0_taken_stack (msg := msg) (R := R)) (pow_block_0_taken_memory (mem := mem)) rdata st (C + (30 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 0) rfl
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
  have r8 := r7.jumpiT d7.head hcond (Examples.Pow.Bytecode.jumpdest_code (t := 15) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem pow_block_0_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork powBytecode msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 15 (pow_block_0_taken_stack (msg := msg) (R := R)) (pow_block_0_taken_memory (mem := mem)) rdata st C' := by
  exact RD.pack (pow_block_0_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `pow_block_0_fallthrough`. -/
abbrev pow_block_0_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Final memory for bytecode block summary `pow_block_0_fallthrough`. -/
abbrev pow_block_0_fallthrough_memory {mem : ByteArray} : ByteArray :=
  (writeWord mem (64 : U256) (128 : U256))

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem pow_block_0_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork powBytecode msg g e0 0 R mem rdata st C)
    : RD fork powBytecode msg g e0 12 (pow_block_0_fallthrough_stack (msg := msg) (R := R)) (pow_block_0_fallthrough_memory (mem := mem)) rdata st (C + (30 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 0) rfl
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
theorem pow_block_0_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork powBytecode msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 12 (pow_block_0_fallthrough_stack (msg := msg) (R := R)) (pow_block_0_fallthrough_memory (mem := mem)) rdata st C' := by
  exact RD.pack (pow_block_0_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 12. -/
theorem pow_block_12 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork powBytecode msg g e0 12 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.Pow.Bytecode.decodes_code hF (t := 0) rfl).drop 8 12 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `pow_block_15_taken`. -/
abbrev pow_block_15_taken_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 15. -/
theorem pow_block_15_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) ≠ 0)
    (h : RD fork powBytecode msg g e0 15 (x0 :: R) mem rdata st C)
    : RD fork powBytecode msg g e0 41 (pow_block_15_taken_stack (R := R)) mem rdata st (C + (24)) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 15) rfl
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
  have r7 := r6.jumpiT d6.head hcond (Examples.Pow.Bytecode.jumpdest_code (t := 41) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem pow_block_15_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) ≠ 0)
    (h : RD fork powBytecode msg g e0 15 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 41 (pow_block_15_taken_stack (R := R)) mem rdata st C' := by
  exact RD.pack (pow_block_15_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `pow_block_15_fallthrough`. -/
abbrev pow_block_15_fallthrough_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 15. -/
theorem pow_block_15_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) = 0)
    (h : RD fork powBytecode msg g e0 15 (x0 :: R) mem rdata st C)
    : RD fork powBytecode msg g e0 25 (pow_block_15_fallthrough_stack (R := R)) mem rdata st (C + (24)) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 15) rfl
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
theorem pow_block_15_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) = 0)
    (h : RD fork powBytecode msg g e0 15 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 25 (pow_block_15_fallthrough_stack (R := R)) mem rdata st C' := by
  exact RD.pack (pow_block_15_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `pow_block_25_taken`. -/
abbrev pow_block_25_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((bitwiseShr (224 : U256) (loadWord msg.data 0 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 25. -/
theorem pow_block_25_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1143701499 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) ≠ 0)
    (h : RD fork powBytecode msg g e0 25 R mem rdata st C)
    : RD fork powBytecode msg g e0 45 (pow_block_25_taken_stack (msg := msg) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := (Examples.Pow.Bytecode.decodes_code hF (t := 15) rfl).drop 7 25 rfl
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
  have r6 := r5.push4 (1143701499 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 5 rfl
  have r7 := r6.eq d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (45 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (Examples.Pow.Bytecode.jumpdest_code (t := 45) rfl rfl)
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem pow_block_25_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1143701499 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) ≠ 0)
    (h : RD fork powBytecode msg g e0 25 R mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 45 (pow_block_25_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (pow_block_25_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `pow_block_25_fallthrough`. -/
abbrev pow_block_25_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((bitwiseShr (224 : U256) (loadWord msg.data 0 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 25. -/
theorem pow_block_25_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1143701499 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) = 0)
    (h : RD fork powBytecode msg g e0 25 R mem rdata st C)
    : RD fork powBytecode msg g e0 41 (pow_block_25_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := (Examples.Pow.Bytecode.decodes_code hF (t := 15) rfl).drop 7 25 rfl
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
  have r6 := r5.push4 (1143701499 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 5 rfl
  have r7 := r6.eq d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (45 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem pow_block_25_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1143701499 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) = 0)
    (h : RD fork powBytecode msg g e0 25 R mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 41 (pow_block_25_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (pow_block_25_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 41. -/
theorem pow_block_41 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork powBytecode msg g e0 41 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 41) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head

/-- Final stack for bytecode block summary `pow_block_45`. -/
abbrev pow_block_45_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((4 : U256) :: ((4 : U256) + ((BitVec.ofNat 256 msg.data.size) - (4 : U256))) :: (66 : U256) :: (71 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 45. -/
theorem pow_block_45 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork powBytecode msg g e0 45 R mem rdata st C)
    : RD fork powBytecode msg g e0 207 (pow_block_45_stack (msg := msg) (R := R)) mem rdata st (C + (44)) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 45) rfl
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
  have r13 := r12.push2 (207 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jump d13.head (Examples.Pow.Bytecode.jumpdest_code (t := 207) rfl rfl)
  exact RD.normalizeCounters r14 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem pow_block_45_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork powBytecode msg g e0 45 R mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 207 (pow_block_45_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (pow_block_45 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 66. -/
theorem pow_block_66 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork powBytecode msg g e0 66 R mem rdata st C)
    : RD fork powBytecode msg g e0 93 R mem rdata st (C + (12)) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 66) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (93 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.Pow.Bytecode.jumpdest_code (t := 93) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem pow_block_66_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork powBytecode msg g e0 66 R mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 93 R mem rdata st C' := by
  exact RD.pack (pow_block_66 hF hstack h)

/-- Final stack for bytecode block summary `pow_block_71`. -/
abbrev pow_block_71_stack {x0 : U256} {R : List U256} {m74 : U256} : List U256 :=
  (m74 :: x0 :: (84 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 71. -/
theorem pow_block_71 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m74 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm74 : Holds mem 64 (wordBytes m74))
    (h : RD fork powBytecode msg g e0 71 (x0 :: R) mem rdata st C)
    : RD fork powBytecode msg g e0 265 (pow_block_71_stack (x0 := x0) (R := R) (m74 := m74)) mem rdata st (C + (27)) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 71) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm74
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (84 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.swap2 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (265 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Examples.Pow.Bytecode.jumpdest_code (t := 265) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem pow_block_71_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m74 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm74 : Holds mem 64 (wordBytes m74))
    (h : RD fork powBytecode msg g e0 71 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 265 (pow_block_71_stack (x0 := x0) (R := R) (m74 := m74)) mem rdata st C' := by
  exact RD.pack (pow_block_71 hF hstack hm74 h)

/-- Automatically generated RD summary for bytecode block at pc 84. -/
theorem pow_block_84 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m87 : U256} {out : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hm87 : Holds mem 64 (wordBytes m87))
    (hret : Holds mem m87.toNat out)
    (hretsize : out.size = (x0 - m87).toNat)
    (h : RD fork powBytecode msg g e0 84 (x0 :: R) mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 84) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm87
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

/-- Final stack for bytecode block summary `pow_block_93_taken`. -/
abbrev pow_block_93_taken_stack {x0 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 93. -/
theorem pow_block_93_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (lessThan x0 (256 : U256)) ≠ 0)
    (h : RD fork powBytecode msg g e0 93 (x0 :: R) mem rdata st C)
    : RD fork powBytecode msg g e0 107 (pow_block_93_taken_stack (x0 := x0) (R := R)) mem rdata st (C + (25)) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 93) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (256 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.lt d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (107 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.Pow.Bytecode.jumpdest_code (t := 107) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem pow_block_93_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (lessThan x0 (256 : U256)) ≠ 0)
    (h : RD fork powBytecode msg g e0 93 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 107 (pow_block_93_taken_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (pow_block_93_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `pow_block_93_fallthrough`. -/
abbrev pow_block_93_fallthrough_stack {x0 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 93. -/
theorem pow_block_93_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (lessThan x0 (256 : U256)) = 0)
    (h : RD fork powBytecode msg g e0 93 (x0 :: R) mem rdata st C)
    : RD fork powBytecode msg g e0 104 (pow_block_93_fallthrough_stack (x0 := x0) (R := R)) mem rdata st (C + (25)) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 93) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (256 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.lt d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (107 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem pow_block_93_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (lessThan x0 (256 : U256)) = 0)
    (h : RD fork powBytecode msg g e0 93 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 104 (pow_block_93_fallthrough_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (pow_block_93_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 104. -/
theorem pow_block_104 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork powBytecode msg g e0 104 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.Pow.Bytecode.decodes_code hF (t := 93) rfl).drop 7 104 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `pow_block_107`. -/
abbrev pow_block_107_stack {R : List U256} : List U256 :=
  ((0 : U256) :: (1 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 107. -/
theorem pow_block_107 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork powBytecode msg g e0 107 R mem rdata st C)
    : RD fork powBytecode msg g e0 117 (pow_block_107_stack (R := R)) mem rdata st (C + (20)) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 107) rfl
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
  have r6 := r5.push0 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.pop d8.head
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem pow_block_107_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork powBytecode msg g e0 107 R mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 117 (pow_block_107_stack (R := R)) mem rdata st C' := by
  exact RD.pack (pow_block_107 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 117. -/
theorem pow_block_117_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (lessThan x0 x3)) ≠ 0)
    (h : RD fork powBytecode msg g e0 117 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork powBytecode msg g e0 142 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 117) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup4 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.lt d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (142 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.Pow.Bytecode.jumpdest_code (t := 142) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem pow_block_117_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (lessThan x0 x3)) ≠ 0)
    (h : RD fork powBytecode msg g e0 117 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 142 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C' := by
  exact RD.pack (pow_block_117_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 117. -/
theorem pow_block_117_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (lessThan x0 x3)) = 0)
    (h : RD fork powBytecode msg g e0 117 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork powBytecode msg g e0 126 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 117) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup4 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.lt d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (142 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem pow_block_117_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (lessThan x0 x3)) = 0)
    (h : RD fork powBytecode msg g e0 117 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 126 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C' := by
  exact RD.pack (pow_block_117_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `pow_block_126`. -/
abbrev pow_block_126_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((x0 + (1 : U256)) :: (x1 * (2 : U256)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 126. -/
theorem pow_block_126 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork powBytecode msg g e0 126 (x0 :: x1 :: R) mem rdata st C)
    : RD fork powBytecode msg g e0 117 (pow_block_126_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (41)) := by
  have r0 := h
  have d0 := (Examples.Pow.Bytecode.decodes_code hF (t := 117) rfl).drop 7 126 rfl
  have r1 := r0.push1 (2 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup3 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.mul d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.swap2 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (1 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup2 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.pop d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (117 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jump d11.head (Examples.Pow.Bytecode.jumpdest_code (t := 117) rfl rfl)
  exact RD.normalizeCounters r12 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem pow_block_126_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork powBytecode msg g e0 126 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 117 (pow_block_126_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (pow_block_126 hF hstack h)

/-- Final stack for bytecode block summary `pow_block_142`. -/
abbrev pow_block_142_stack {x1 : U256} {R : List U256} : List U256 :=
  (x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 142. -/
theorem pow_block_142 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations powBytecode) x4.toNat = true)
    (h : RD fork powBytecode msg g e0 142 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : RD fork powBytecode msg g e0 x4.toNat (pow_block_142_stack (x1 := x1) (R := R)) mem rdata st (C + (29)) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 142) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap3 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.swap2 d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.pop d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.jump d9.head hvalid
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem pow_block_142_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations powBytecode) x4.toNat = true)
    (h : RD fork powBytecode msg g e0 142 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 x4.toNat (pow_block_142_stack (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (pow_block_142 hF hstack hvalid h)

/-- Automatically generated RD summary for bytecode block at pc 152. -/
theorem pow_block_152 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork powBytecode msg g e0 152 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 152) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head

/-- Final stack for bytecode block summary `pow_block_156`. -/
abbrev pow_block_156_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 156. -/
theorem pow_block_156 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations powBytecode) x1.toNat = true)
    (h : RD fork powBytecode msg g e0 156 (x0 :: x1 :: R) mem rdata st C)
    : RD fork powBytecode msg g e0 x1.toNat (pow_block_156_stack (x0 := x0) (R := R)) mem rdata st (C + (27)) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 156) rfl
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
theorem pow_block_156_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations powBytecode) x1.toNat = true)
    (h : RD fork powBytecode msg g e0 156 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 x1.toNat (pow_block_156_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (pow_block_156 hF hstack hvalid h)

/-- Final stack for bytecode block summary `pow_block_165`. -/
abbrev pow_block_165_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (174 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 165. -/
theorem pow_block_165 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork powBytecode msg g e0 165 (x0 :: R) mem rdata st C)
    : RD fork powBytecode msg g e0 156 (pow_block_165_stack (x0 := x0) (R := R)) mem rdata st (C + (18)) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 165) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (174 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (156 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Examples.Pow.Bytecode.jumpdest_code (t := 156) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem pow_block_165_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork powBytecode msg g e0 165 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 156 (pow_block_165_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (pow_block_165 hF hstack h)

/-- Final stack for bytecode block summary `pow_block_174_taken`. -/
abbrev pow_block_174_taken_stack {x1 : U256} {R : List U256} : List U256 :=
  (x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 174. -/
theorem pow_block_174_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal x1 x0) ≠ 0)
    (h : RD fork powBytecode msg g e0 174 (x0 :: x1 :: R) mem rdata st C)
    : RD fork powBytecode msg g e0 184 (pow_block_174_taken_stack (x1 := x1) (R := R)) mem rdata st (C + (20)) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 174) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (184 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.Pow.Bytecode.jumpdest_code (t := 184) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem pow_block_174_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal x1 x0) ≠ 0)
    (h : RD fork powBytecode msg g e0 174 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 184 (pow_block_174_taken_stack (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (pow_block_174_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `pow_block_174_fallthrough`. -/
abbrev pow_block_174_fallthrough_stack {x1 : U256} {R : List U256} : List U256 :=
  (x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 174. -/
theorem pow_block_174_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal x1 x0) = 0)
    (h : RD fork powBytecode msg g e0 174 (x0 :: x1 :: R) mem rdata st C)
    : RD fork powBytecode msg g e0 181 (pow_block_174_fallthrough_stack (x1 := x1) (R := R)) mem rdata st (C + (20)) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 174) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (184 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem pow_block_174_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal x1 x0) = 0)
    (h : RD fork powBytecode msg g e0 174 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 181 (pow_block_174_fallthrough_stack (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (pow_block_174_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 181. -/
theorem pow_block_181 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork powBytecode msg g e0 181 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.Pow.Bytecode.decodes_code hF (t := 174) rfl).drop 5 181 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `pow_block_184`. -/
abbrev pow_block_184_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 184. -/
theorem pow_block_184 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations powBytecode) x1.toNat = true)
    (h : RD fork powBytecode msg g e0 184 (x0 :: x1 :: R) mem rdata st C)
    : RD fork powBytecode msg g e0 x1.toNat (pow_block_184_stack (R := R)) mem rdata st (C + (11)) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 184) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.jump d2.head hvalid
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem pow_block_184_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations powBytecode) x1.toNat = true)
    (h : RD fork powBytecode msg g e0 184 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 x1.toNat (pow_block_184_stack (R := R)) mem rdata st C' := by
  exact RD.pack (pow_block_184 hF hvalid h)

/-- Final stack for bytecode block summary `pow_block_187`. -/
abbrev pow_block_187_stack {msg : Message fork} {x0 : U256} {R : List U256} : List U256 :=
  ((loadWord msg.data x0.toNat 32) :: (201 : U256) :: (loadWord msg.data x0.toNat 32) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 187. -/
theorem pow_block_187 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork powBytecode msg g e0 187 (x0 :: R) mem rdata st C)
    : RD fork powBytecode msg g e0 165 (pow_block_187_stack (msg := msg) (x0 := x0) (R := R)) mem rdata st (C + (31)) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 187) rfl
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
  have r7 := r6.push2 (201 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.dup2 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (165 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jump d9.head (Examples.Pow.Bytecode.jumpdest_code (t := 165) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem pow_block_187_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork powBytecode msg g e0 187 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 165 (pow_block_187_stack (msg := msg) (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (pow_block_187 hF hstack h)

/-- Final stack for bytecode block summary `pow_block_201`. -/
abbrev pow_block_201_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 201. -/
theorem pow_block_201 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations powBytecode) x3.toNat = true)
    (h : RD fork powBytecode msg g e0 201 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork powBytecode msg g e0 x3.toNat (pow_block_201_stack (x0 := x0) (R := R)) mem rdata st (C + (19)) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 201) rfl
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
theorem pow_block_201_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations powBytecode) x3.toNat = true)
    (h : RD fork powBytecode msg g e0 201 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 x3.toNat (pow_block_201_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (pow_block_201 hF hvalid h)

/-- Final stack for bytecode block summary `pow_block_207_taken`. -/
abbrev pow_block_207_taken_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 207. -/
theorem pow_block_207_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) ≠ 0)
    (h : RD fork powBytecode msg g e0 207 (x0 :: x1 :: R) mem rdata st C)
    : RD fork powBytecode msg g e0 228 (pow_block_207_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (34)) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 207) rfl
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
  have r9 := r8.push2 (228 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiT d9.head hcond (Examples.Pow.Bytecode.jumpdest_code (t := 228) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem pow_block_207_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) ≠ 0)
    (h : RD fork powBytecode msg g e0 207 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 228 (pow_block_207_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (pow_block_207_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `pow_block_207_fallthrough`. -/
abbrev pow_block_207_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 207. -/
theorem pow_block_207_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) = 0)
    (h : RD fork powBytecode msg g e0 207 (x0 :: x1 :: R) mem rdata st C)
    : RD fork powBytecode msg g e0 220 (pow_block_207_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (34)) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 207) rfl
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
  have r9 := r8.push2 (228 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiNT d9.head hcond
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem pow_block_207_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) = 0)
    (h : RD fork powBytecode msg g e0 207 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 220 (pow_block_207_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (pow_block_207_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `pow_block_220`. -/
abbrev pow_block_220_stack {R : List U256} : List U256 :=
  ((227 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 220. -/
theorem pow_block_220 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork powBytecode msg g e0 220 R mem rdata st C)
    : RD fork powBytecode msg g e0 152 (pow_block_220_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.Pow.Bytecode.decodes_code hF (t := 207) rfl).drop 10 220 rfl
  have r1 := r0.push2 (227 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (152 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.Pow.Bytecode.jumpdest_code (t := 152) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem pow_block_220_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork powBytecode msg g e0 220 R mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 152 (pow_block_220_stack (R := R)) mem rdata st C' := by
  exact RD.pack (pow_block_220 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 227. -/
theorem pow_block_227 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork powBytecode msg g e0 227 R mem rdata st C)
    : RD fork powBytecode msg g e0 228 R mem rdata st (C + (1)) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 227) rfl
  have r1 := r0.jumpdest d0.head
  exact RD.normalizeCounters r1 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem pow_block_227_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork powBytecode msg g e0 227 R mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 228 R mem rdata st C' := by
  exact RD.pack (pow_block_227 hF h)

/-- Final stack for bytecode block summary `pow_block_228`. -/
abbrev pow_block_228_stack {x0 : U256} {x1 : U256} {x2 : U256} {R : List U256} : List U256 :=
  ((x1 + (0 : U256)) :: x2 :: (241 : U256) :: (0 : U256) :: x0 :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 228. -/
theorem pow_block_228 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork powBytecode msg g e0 228 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork powBytecode msg g e0 187 (pow_block_228_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st (C + (29)) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 228) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (241 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.dup5 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup3 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup6 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (187 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jump d8.head (Examples.Pow.Bytecode.jumpdest_code (t := 187) rfl rfl)
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem pow_block_228_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork powBytecode msg g e0 228 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 187 (pow_block_228_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (pow_block_228 hF hstack h)

/-- Final stack for bytecode block summary `pow_block_241`. -/
abbrev pow_block_241_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 241. -/
theorem pow_block_241 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations powBytecode) x5.toNat = true)
    (h : RD fork powBytecode msg g e0 241 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : RD fork powBytecode msg g e0 x5.toNat (pow_block_241_stack (x0 := x0) (R := R)) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 241) rfl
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
  have r6 := r5.swap2 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.jump d8.head hvalid
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem pow_block_241_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations powBytecode) x5.toNat = true)
    (h : RD fork powBytecode msg g e0 241 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 x5.toNat (pow_block_241_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (pow_block_241 hF hvalid h)

/-- Final stack for bytecode block summary `pow_block_250`. -/
abbrev pow_block_250_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (259 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 250. -/
theorem pow_block_250 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork powBytecode msg g e0 250 (x0 :: R) mem rdata st C)
    : RD fork powBytecode msg g e0 156 (pow_block_250_stack (x0 := x0) (R := R)) mem rdata st (C + (18)) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 250) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (259 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (156 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Examples.Pow.Bytecode.jumpdest_code (t := 156) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem pow_block_250_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork powBytecode msg g e0 250 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 156 (pow_block_250_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (pow_block_250 hF hstack h)

/-- Final stack for bytecode block summary `pow_block_259`. -/
abbrev pow_block_259_stack {R : List U256} : List U256 :=
  R

/-- Final memory for bytecode block summary `pow_block_259`. -/
abbrev pow_block_259_memory {mem : ByteArray} {x0 : U256} {x2 : U256} : ByteArray :=
  (writeWord mem x2 x0)

/-- Automatically generated RD summary for bytecode block at pc 259. -/
theorem pow_block_259 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations powBytecode) x3.toNat = true)
    (h : RD fork powBytecode msg g e0 259 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork powBytecode msg g e0 x3.toNat (pow_block_259_stack (R := R)) (pow_block_259_memory (mem := mem) (x0 := x0) (x2 := x2)) rdata st (C + (19 + growCost mem [(x2, 32)])) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 259) rfl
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
theorem pow_block_259_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations powBytecode) x3.toNat = true)
    (h : RD fork powBytecode msg g e0 259 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 x3.toNat (pow_block_259_stack (R := R)) (pow_block_259_memory (mem := mem) (x0 := x0) (x2 := x2)) rdata st C' := by
  exact RD.pack (pow_block_259 hF hstack hvalid h)

/-- Final stack for bytecode block summary `pow_block_265`. -/
abbrev pow_block_265_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  (x1 :: (x0 + (0 : U256)) :: (284 : U256) :: (x0 + (32 : U256)) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 265. -/
theorem pow_block_265 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork powBytecode msg g e0 265 (x0 :: x1 :: R) mem rdata st C)
    : RD fork powBytecode msg g e0 250 (pow_block_265_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (42)) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 265) rfl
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
  have r8 := r7.push2 (284 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.push0 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup4 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (250 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jump d13.head (Examples.Pow.Bytecode.jumpdest_code (t := 250) rfl rfl)
  exact RD.normalizeCounters r14 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem pow_block_265_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork powBytecode msg g e0 265 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 250 (pow_block_265_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (pow_block_265 hF hstack h)

/-- Final stack for bytecode block summary `pow_block_284`. -/
abbrev pow_block_284_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 284. -/
theorem pow_block_284 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations powBytecode) x3.toNat = true)
    (h : RD fork powBytecode msg g e0 284 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork powBytecode msg g e0 x3.toNat (pow_block_284_stack (x0 := x0) (R := R)) mem rdata st (C + (19)) := by
  have r0 := h
  have d0 := Examples.Pow.Bytecode.decodes_code hF (t := 284) rfl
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
theorem pow_block_284_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations powBytecode) x3.toNat = true)
    (h : RD fork powBytecode msg g e0 284 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork powBytecode msg g e0 x3.toNat (pow_block_284_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (pow_block_284 hF hvalid h)

end Examples.Pow.RuntimeBlocks
