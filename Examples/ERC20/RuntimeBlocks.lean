import Reasoning.Reach
import Reasoning.Memory
import Reasoning.JumpDest
import Examples.ERC20.Bytecode

namespace Examples.ERC20.RuntimeBlocks

open EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `erc20_block_0_taken`. -/
abbrev erc20_block_0_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Final memory for bytecode block summary `erc20_block_0_taken`. -/
abbrev erc20_block_0_taken_memory {mem : ByteArray} : ByteArray :=
  (writeWord mem (64 : U256) (128 : U256))

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem erc20_block_0_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 0 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 15 (erc20_block_0_taken_stack (msg := msg) (R := R)) (erc20_block_0_taken_memory (mem := mem)) rdata st (C + (30 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 0) rfl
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
  have r8 := r7.jumpiT d7.head hcond (Examples.ERC20.Bytecode.jumpdest_code (t := 15) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_0_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 15 (erc20_block_0_taken_stack (msg := msg) (R := R)) (erc20_block_0_taken_memory (mem := mem)) rdata st C' := by
  exact RD.pack (erc20_block_0_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `erc20_block_0_fallthrough`. -/
abbrev erc20_block_0_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Final memory for bytecode block summary `erc20_block_0_fallthrough`. -/
abbrev erc20_block_0_fallthrough_memory {mem : ByteArray} : ByteArray :=
  (writeWord mem (64 : U256) (128 : U256))

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem erc20_block_0_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork erc20Bytecode msg g e0 0 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 12 (erc20_block_0_fallthrough_stack (msg := msg) (R := R)) (erc20_block_0_fallthrough_memory (mem := mem)) rdata st (C + (30 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 0) rfl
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
theorem erc20_block_0_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork erc20Bytecode msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 12 (erc20_block_0_fallthrough_stack (msg := msg) (R := R)) (erc20_block_0_fallthrough_memory (mem := mem)) rdata st C' := by
  exact RD.pack (erc20_block_0_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 12. -/
theorem erc20_block_12 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 12 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code hF (t := 0) rfl).drop 8 12 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `erc20_block_15_taken`. -/
abbrev erc20_block_15_taken_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 15. -/
theorem erc20_block_15_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 15 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 96 (erc20_block_15_taken_stack (R := R)) mem rdata st (C + (24)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 15) rfl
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
  have r6 := r5.push2 (96 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.ERC20.Bytecode.jumpdest_code (t := 96) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_15_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 15 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 96 (erc20_block_15_taken_stack (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_15_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `erc20_block_15_fallthrough`. -/
abbrev erc20_block_15_fallthrough_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 15. -/
theorem erc20_block_15_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) = 0)
    (h : RD fork erc20Bytecode msg g e0 15 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 25 (erc20_block_15_fallthrough_stack (R := R)) mem rdata st (C + (24)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 15) rfl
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
  have r6 := r5.push2 (96 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_15_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) = 0)
    (h : RD fork erc20Bytecode msg g e0 15 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 25 (erc20_block_15_fallthrough_stack (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_15_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `erc20_block_25_taken`. -/
abbrev erc20_block_25_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((bitwiseShr (224 : U256) (loadWord msg.data 0 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 25. -/
theorem erc20_block_25_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (157198259 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 25 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 100 (erc20_block_25_taken_stack (msg := msg) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code hF (t := 15) rfl).drop 7 25 rfl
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
  have r6 := r5.push4 (157198259 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 5 rfl
  have r7 := r6.eq d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (100 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (Examples.ERC20.Bytecode.jumpdest_code (t := 100) rfl rfl)
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_25_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (157198259 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 25 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 100 (erc20_block_25_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_25_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `erc20_block_25_fallthrough`. -/
abbrev erc20_block_25_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((bitwiseShr (224 : U256) (loadWord msg.data 0 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 25. -/
theorem erc20_block_25_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (157198259 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) = 0)
    (h : RD fork erc20Bytecode msg g e0 25 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 41 (erc20_block_25_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code hF (t := 15) rfl).drop 7 25 rfl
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
  have r6 := r5.push4 (157198259 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 5 rfl
  have r7 := r6.eq d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (100 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_25_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (157198259 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) = 0)
    (h : RD fork erc20Bytecode msg g e0 25 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 41 (erc20_block_25_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_25_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 41. -/
theorem erc20_block_41_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (404098525 : U256) x0) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 41 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 148 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code hF (t := 15) rfl).drop 16 41 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (404098525 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (148 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.ERC20.Bytecode.jumpdest_code (t := 148) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_41_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (404098525 : U256) x0) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 41 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 148 (x0 :: R) mem rdata st C' := by
  exact RD.pack (erc20_block_41_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 41. -/
theorem erc20_block_41_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (404098525 : U256) x0) = 0)
    (h : RD fork erc20Bytecode msg g e0 41 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 52 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code hF (t := 15) rfl).drop 16 41 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (404098525 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (148 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_41_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (404098525 : U256) x0) = 0)
    (h : RD fork erc20Bytecode msg g e0 41 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 52 (x0 :: R) mem rdata st C' := by
  exact RD.pack (erc20_block_41_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 52. -/
theorem erc20_block_52_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (599290589 : U256) x0) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 52 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 178 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code hF (t := 15) rfl).drop 21 52 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (599290589 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (178 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.ERC20.Bytecode.jumpdest_code (t := 178) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_52_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (599290589 : U256) x0) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 52 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 178 (x0 :: R) mem rdata st C' := by
  exact RD.pack (erc20_block_52_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 52. -/
theorem erc20_block_52_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (599290589 : U256) x0) = 0)
    (h : RD fork erc20Bytecode msg g e0 52 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 63 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code hF (t := 15) rfl).drop 21 52 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (599290589 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (178 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_52_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (599290589 : U256) x0) = 0)
    (h : RD fork erc20Bytecode msg g e0 52 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 63 (x0 :: R) mem rdata st C' := by
  exact RD.pack (erc20_block_52_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 63. -/
theorem erc20_block_63_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1889567281 : U256) x0) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 63 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 226 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code hF (t := 15) rfl).drop 26 63 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (1889567281 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (226 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.ERC20.Bytecode.jumpdest_code (t := 226) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_63_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1889567281 : U256) x0) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 63 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 226 (x0 :: R) mem rdata st C' := by
  exact RD.pack (erc20_block_63_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 63. -/
theorem erc20_block_63_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1889567281 : U256) x0) = 0)
    (h : RD fork erc20Bytecode msg g e0 63 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 74 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code hF (t := 15) rfl).drop 26 63 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (1889567281 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (226 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_63_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1889567281 : U256) x0) = 0)
    (h : RD fork erc20Bytecode msg g e0 63 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 74 (x0 :: R) mem rdata st C' := by
  exact RD.pack (erc20_block_63_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 74. -/
theorem erc20_block_74_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2835717307 : U256) x0) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 74 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 274 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code hF (t := 15) rfl).drop 31 74 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (2835717307 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (274 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.ERC20.Bytecode.jumpdest_code (t := 274) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_74_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2835717307 : U256) x0) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 74 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 274 (x0 :: R) mem rdata st C' := by
  exact RD.pack (erc20_block_74_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 74. -/
theorem erc20_block_74_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2835717307 : U256) x0) = 0)
    (h : RD fork erc20Bytecode msg g e0 74 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 85 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code hF (t := 15) rfl).drop 31 74 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (2835717307 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (274 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_74_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2835717307 : U256) x0) = 0)
    (h : RD fork erc20Bytecode msg g e0 74 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 85 (x0 :: R) mem rdata st C' := by
  exact RD.pack (erc20_block_74_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 85. -/
theorem erc20_block_85_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (3714247998 : U256) x0) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 85 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 322 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code hF (t := 15) rfl).drop 36 85 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (3714247998 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (322 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.ERC20.Bytecode.jumpdest_code (t := 322) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_85_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (3714247998 : U256) x0) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 85 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 322 (x0 :: R) mem rdata st C' := by
  exact RD.pack (erc20_block_85_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 85. -/
theorem erc20_block_85_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (3714247998 : U256) x0) = 0)
    (h : RD fork erc20Bytecode msg g e0 85 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 96 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code hF (t := 15) rfl).drop 36 85 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (3714247998 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (322 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_85_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (3714247998 : U256) x0) = 0)
    (h : RD fork erc20Bytecode msg g e0 85 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 96 (x0 :: R) mem rdata st C' := by
  exact RD.pack (erc20_block_85_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 96. -/
theorem erc20_block_96 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 96 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 96) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head

/-- Final stack for bytecode block summary `erc20_block_100`. -/
abbrev erc20_block_100_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((4 : U256) :: ((4 : U256) + ((BitVec.ofNat 256 msg.data.size) - (4 : U256))) :: (121 : U256) :: (126 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 100. -/
theorem erc20_block_100 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 100 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1945 (erc20_block_100_stack (msg := msg) (R := R)) mem rdata st (C + (44)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 100) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (126 : U256) d1.head d1.data (by rd_ov)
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
  have r10 := r9.push2 (121 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.swap2 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.swap1 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (1945 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jump d13.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1945) rfl rfl)
  exact RD.normalizeCounters r14 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_100_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 100 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1945 (erc20_block_100_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_100 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 121. -/
theorem erc20_block_121 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 121 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 370 R mem rdata st (C + (12)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 121) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (370 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.ERC20.Bytecode.jumpdest_code (t := 370) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_121_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 121 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 370 R mem rdata st C' := by
  exact RD.pack (erc20_block_121 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_126`. -/
abbrev erc20_block_126_stack {x0 : U256} {R : List U256} {m129 : U256} : List U256 :=
  (m129 :: x0 :: (139 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 126. -/
theorem erc20_block_126 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m129 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm129 : Holds mem 64 (wordBytes m129))
    (h : RD fork erc20Bytecode msg g e0 126 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2033 (erc20_block_126_stack (x0 := x0) (R := R) (m129 := m129)) mem rdata st (C + (27)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 126) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm129
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (139 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.swap2 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (2033 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2033) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_126_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m129 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm129 : Holds mem 64 (wordBytes m129))
    (h : RD fork erc20Bytecode msg g e0 126 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2033 (erc20_block_126_stack (x0 := x0) (R := R) (m129 := m129)) mem rdata st C' := by
  exact RD.pack (erc20_block_126 hF hstack hm129 h)

/-- Automatically generated RD summary for bytecode block at pc 139. -/
theorem erc20_block_139 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m142 : U256} {out : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hm142 : Holds mem 64 (wordBytes m142))
    (hret : Holds mem m142.toNat out)
    (hretsize : out.size = (x0 - m142).toNat)
    (h : RD fork erc20Bytecode msg g e0 139 (x0 :: R) mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 139) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm142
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

/-- Final stack for bytecode block summary `erc20_block_148`. -/
abbrev erc20_block_148_stack {R : List U256} : List U256 :=
  ((156 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 148. -/
theorem erc20_block_148 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 148 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 607 (erc20_block_148_stack (R := R)) mem rdata st (C + (15)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 148) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (156 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (607 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jump d3.head (Examples.ERC20.Bytecode.jumpdest_code (t := 607) rfl rfl)
  exact RD.normalizeCounters r4 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_148_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 148 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 607 (erc20_block_148_stack (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_148 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_156`. -/
abbrev erc20_block_156_stack {x0 : U256} {R : List U256} {m159 : U256} : List U256 :=
  (m159 :: x0 :: (169 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 156. -/
theorem erc20_block_156 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m159 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm159 : Holds mem 64 (wordBytes m159))
    (h : RD fork erc20Bytecode msg g e0 156 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2073 (erc20_block_156_stack (x0 := x0) (R := R) (m159 := m159)) mem rdata st (C + (27)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 156) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm159
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (169 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.swap2 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (2073 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2073) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_156_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m159 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm159 : Holds mem 64 (wordBytes m159))
    (h : RD fork erc20Bytecode msg g e0 156 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2073 (erc20_block_156_stack (x0 := x0) (R := R) (m159 := m159)) mem rdata st C' := by
  exact RD.pack (erc20_block_156 hF hstack hm159 h)

/-- Automatically generated RD summary for bytecode block at pc 169. -/
theorem erc20_block_169 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m172 : U256} {out : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hm172 : Holds mem 64 (wordBytes m172))
    (hret : Holds mem m172.toNat out)
    (hretsize : out.size = (x0 - m172).toNat)
    (h : RD fork erc20Bytecode msg g e0 169 (x0 :: R) mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 169) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm172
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

/-- Final stack for bytecode block summary `erc20_block_178`. -/
abbrev erc20_block_178_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((4 : U256) :: ((4 : U256) + ((BitVec.ofNat 256 msg.data.size) - (4 : U256))) :: (199 : U256) :: (204 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 178. -/
theorem erc20_block_178 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 178 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2098 (erc20_block_178_stack (msg := msg) (R := R)) mem rdata st (C + (44)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 178) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (204 : U256) d1.head d1.data (by rd_ov)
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
  have r10 := r9.push2 (199 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.swap2 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.swap1 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (2098 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jump d13.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2098) rfl rfl)
  exact RD.normalizeCounters r14 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_178_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 178 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2098 (erc20_block_178_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_178 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 199. -/
theorem erc20_block_199 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 199 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 613 R mem rdata st (C + (12)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 199) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (613 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.ERC20.Bytecode.jumpdest_code (t := 613) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_199_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 199 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 613 R mem rdata st C' := by
  exact RD.pack (erc20_block_199 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_204`. -/
abbrev erc20_block_204_stack {x0 : U256} {R : List U256} {m207 : U256} : List U256 :=
  (m207 :: x0 :: (217 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 204. -/
theorem erc20_block_204 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m207 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm207 : Holds mem 64 (wordBytes m207))
    (h : RD fork erc20Bytecode msg g e0 204 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2033 (erc20_block_204_stack (x0 := x0) (R := R) (m207 := m207)) mem rdata st (C + (27)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 204) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm207
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (217 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.swap2 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (2033 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2033) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_204_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m207 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm207 : Holds mem 64 (wordBytes m207))
    (h : RD fork erc20Bytecode msg g e0 204 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2033 (erc20_block_204_stack (x0 := x0) (R := R) (m207 := m207)) mem rdata st C' := by
  exact RD.pack (erc20_block_204 hF hstack hm207 h)

/-- Automatically generated RD summary for bytecode block at pc 217. -/
theorem erc20_block_217 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m220 : U256} {out : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hm220 : Holds mem 64 (wordBytes m220))
    (hret : Holds mem m220.toNat out)
    (hretsize : out.size = (x0 - m220).toNat)
    (h : RD fork erc20Bytecode msg g e0 217 (x0 :: R) mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 217) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm220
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

/-- Final stack for bytecode block summary `erc20_block_226`. -/
abbrev erc20_block_226_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((4 : U256) :: ((4 : U256) + ((BitVec.ofNat 256 msg.data.size) - (4 : U256))) :: (247 : U256) :: (252 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 226. -/
theorem erc20_block_226 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 226 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2178 (erc20_block_226_stack (msg := msg) (R := R)) mem rdata st (C + (44)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 226) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (252 : U256) d1.head d1.data (by rd_ov)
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
  have r10 := r9.push2 (247 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.swap2 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.swap1 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (2178 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jump d13.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2178) rfl rfl)
  exact RD.normalizeCounters r14 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_226_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 226 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2178 (erc20_block_226_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_226 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 247. -/
theorem erc20_block_247 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 247 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1345 R mem rdata st (C + (12)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 247) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (1345 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1345) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_247_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 247 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1345 R mem rdata st C' := by
  exact RD.pack (erc20_block_247 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_252`. -/
abbrev erc20_block_252_stack {x0 : U256} {R : List U256} {m255 : U256} : List U256 :=
  (m255 :: x0 :: (265 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 252. -/
theorem erc20_block_252 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m255 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm255 : Holds mem 64 (wordBytes m255))
    (h : RD fork erc20Bytecode msg g e0 252 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2073 (erc20_block_252_stack (x0 := x0) (R := R) (m255 := m255)) mem rdata st (C + (27)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 252) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm255
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (265 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.swap2 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (2073 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2073) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_252_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m255 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm255 : Holds mem 64 (wordBytes m255))
    (h : RD fork erc20Bytecode msg g e0 252 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2073 (erc20_block_252_stack (x0 := x0) (R := R) (m255 := m255)) mem rdata st C' := by
  exact RD.pack (erc20_block_252 hF hstack hm255 h)

/-- Automatically generated RD summary for bytecode block at pc 265. -/
theorem erc20_block_265 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m268 : U256} {out : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hm268 : Holds mem 64 (wordBytes m268))
    (hret : Holds mem m268.toNat out)
    (hretsize : out.size = (x0 - m268).toNat)
    (h : RD fork erc20Bytecode msg g e0 265 (x0 :: R) mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 265) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm268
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

/-- Final stack for bytecode block summary `erc20_block_274`. -/
abbrev erc20_block_274_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((4 : U256) :: ((4 : U256) + ((BitVec.ofNat 256 msg.data.size) - (4 : U256))) :: (295 : U256) :: (300 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 274. -/
theorem erc20_block_274 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 274 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1945 (erc20_block_274_stack (msg := msg) (R := R)) mem rdata st (C + (44)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 274) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (300 : U256) d1.head d1.data (by rd_ov)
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
  have r10 := r9.push2 (295 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.swap2 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.swap1 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (1945 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jump d13.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1945) rfl rfl)
  exact RD.normalizeCounters r14 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_274_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 274 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1945 (erc20_block_274_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_274 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 295. -/
theorem erc20_block_295 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 295 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1365 R mem rdata st (C + (12)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 295) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (1365 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1365) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_295_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 295 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1365 R mem rdata st C' := by
  exact RD.pack (erc20_block_295 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_300`. -/
abbrev erc20_block_300_stack {x0 : U256} {R : List U256} {m303 : U256} : List U256 :=
  (m303 :: x0 :: (313 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 300. -/
theorem erc20_block_300 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m303 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm303 : Holds mem 64 (wordBytes m303))
    (h : RD fork erc20Bytecode msg g e0 300 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2033 (erc20_block_300_stack (x0 := x0) (R := R) (m303 := m303)) mem rdata st (C + (27)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 300) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm303
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (313 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.swap2 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (2033 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2033) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_300_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m303 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm303 : Holds mem 64 (wordBytes m303))
    (h : RD fork erc20Bytecode msg g e0 300 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2033 (erc20_block_300_stack (x0 := x0) (R := R) (m303 := m303)) mem rdata st C' := by
  exact RD.pack (erc20_block_300 hF hstack hm303 h)

/-- Automatically generated RD summary for bytecode block at pc 313. -/
theorem erc20_block_313 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m316 : U256} {out : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hm316 : Holds mem 64 (wordBytes m316))
    (hret : Holds mem m316.toNat out)
    (hretsize : out.size = (x0 - m316).toNat)
    (h : RD fork erc20Bytecode msg g e0 313 (x0 :: R) mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 313) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm316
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

/-- Final stack for bytecode block summary `erc20_block_322`. -/
abbrev erc20_block_322_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((4 : U256) :: ((4 : U256) + ((BitVec.ofNat 256 msg.data.size) - (4 : U256))) :: (343 : U256) :: (348 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 322. -/
theorem erc20_block_322 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 322 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2221 (erc20_block_322_stack (msg := msg) (R := R)) mem rdata st (C + (44)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 322) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (348 : U256) d1.head d1.data (by rd_ov)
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
  have r10 := r9.push2 (343 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.swap2 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.swap1 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (2221 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jump d13.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2221) rfl rfl)
  exact RD.normalizeCounters r14 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_322_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 322 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2221 (erc20_block_322_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_322 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 343. -/
theorem erc20_block_343 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 343 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1768 R mem rdata st (C + (12)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 343) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (1768 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1768) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_343_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 343 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1768 R mem rdata st C' := by
  exact RD.pack (erc20_block_343 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_348`. -/
abbrev erc20_block_348_stack {x0 : U256} {R : List U256} {m351 : U256} : List U256 :=
  (m351 :: x0 :: (361 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 348. -/
theorem erc20_block_348 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m351 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm351 : Holds mem 64 (wordBytes m351))
    (h : RD fork erc20Bytecode msg g e0 348 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2073 (erc20_block_348_stack (x0 := x0) (R := R) (m351 := m351)) mem rdata st (C + (27)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 348) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm351
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (361 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.swap2 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (2073 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2073) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_348_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m351 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm351 : Holds mem 64 (wordBytes m351))
    (h : RD fork erc20Bytecode msg g e0 348 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2073 (erc20_block_348_stack (x0 := x0) (R := R) (m351 := m351)) mem rdata st C' := by
  exact RD.pack (erc20_block_348 hF hstack hm351 h)

/-- Automatically generated RD summary for bytecode block at pc 361. -/
theorem erc20_block_361 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m364 : U256} {out : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hm364 : Holds mem 64 (wordBytes m364))
    (hret : Holds mem m364.toNat out)
    (hretsize : out.size = (x0 - m364).toNat)
    (h : RD fork erc20Bytecode msg g e0 361 (x0 :: R) mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 361) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm364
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

/-- Final stack for bytecode block summary `erc20_block_370`. -/
abbrev erc20_block_370_stack {msg : Message fork} {x0 : U256} {x1 : U256} {R : List U256} {m579 : U256} : List U256 :=
  (m579 :: x0 :: (589 : U256) :: (0x8c5be1e5ebec7d5bd14f71427d1e84f3dd0314c0f7b2291e5b200ac8c7c3b925 : U256) :: (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256) :: (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x1) :: (0 : U256) :: x0 :: x1 :: R)

/-- Final memory for bytecode block summary `erc20_block_370`. -/
abbrev erc20_block_370_memory {msg : Message fork} {mem : ByteArray} {x1 : U256} {kb433 : ByteArray} : ByteArray :=
  (writeWord (writeWord (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (1 : U256)) (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x1))) ((32 : U256) + (0 : U256)) (keccak kb433))

/-- Automatically generated RD summary for bytecode block at pc 370. -/
theorem erc20_block_370 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb433 kb492 : ByteArray} {m579 : U256}
    (hstack : R.length + 10 ≤ 1024)
    (hk433 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (1 : U256)) 0 kb433)
    (hks433 : kb433.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (hk492 : Holds (writeWord (writeWord (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (1 : U256)) (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x1))) ((32 : U256) + (0 : U256)) (keccak kb433)) 0 kb492)
    (hks492 : kb492.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (hstatic : msg.isStatic = false)
    (hm579 : Holds (writeWord (writeWord (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (1 : U256)) (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x1))) ((32 : U256) + (0 : U256)) (keccak kb433)) 64 (wordBytes m579))
    (h : RD fork erc20Bytecode msg g e0 370 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork erc20Bytecode msg g e0 2073 (erc20_block_370_stack (msg := msg) (x0 := x0) (x1 := x1) (R := R) (m579 := m579)) (erc20_block_370_memory (msg := msg) (mem := mem) (x1 := x1) (kb433 := kb433)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb492)) x0) C' := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 370) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (1 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push0 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.caller d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 21 rfl
  have r8 := r7.and d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 21 rfl
  have r10 := r9.and d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (32 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.add d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.dup2 d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.mstoreW d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (32 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.add d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.push0 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.keccakHolds d20.head hk433 hks433 rfl
  have d21 := d20.next 1 rfl
  have r22 := r21.push0 d21.head (by rd_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup6 d22.head (by rd_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d23.head d23.data (by rd_ov)
  have d24 := d23.next 21 rfl
  have r25 := r24.and d24.head
  have d25 := d24.next 1 rfl
  have r26 := r25.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d25.head d25.data (by rd_ov)
  have d26 := d25.next 21 rfl
  have r27 := r26.and d26.head
  have d27 := d26.next 1 rfl
  have r28 := r27.dup2 d27.head (by rd_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.mstoreW d28.head
  have d29 := d28.next 1 rfl
  have r30 := r29.push1 (32 : U256) d29.head d29.data (by rd_ov)
  have d30 := d29.next 2 rfl
  have r31 := r30.add d30.head
  have d31 := d30.next 1 rfl
  have r32 := r31.swap1 d31.head
  have d32 := d31.next 1 rfl
  have r33 := r32.dup2 d32.head (by rd_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.mstoreW d33.head
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (32 : U256) d34.head d34.data (by rd_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.add d35.head
  have d36 := d35.next 1 rfl
  have r37 := r36.push0 d36.head (by rd_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.keccakHolds d37.head hk492 hks492 rfl
  have d38 := d37.next 1 rfl
  have r39 := r38.dup2 d38.head (by rd_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.swap1 d39.head
  have d40 := d39.next 1 rfl
  obtain ⟨C1, hC1, r41⟩ := r40.sstore d40.head hstatic
  have d41 := d40.next 1 rfl
  have r42 := r41.pop d41.head
  have d42 := d41.next 1 rfl
  have r43 := r42.dup3 d42.head (by rd_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d43.head d43.data (by rd_ov)
  have d44 := d43.next 21 rfl
  have r45 := r44.and d44.head
  have d45 := d44.next 1 rfl
  have r46 := r45.caller d45.head (by rd_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d46.head d46.data (by rd_ov)
  have d47 := d46.next 21 rfl
  have r48 := r47.and d47.head
  have d48 := d47.next 1 rfl
  have r49 := r48.push32 (0x8c5be1e5ebec7d5bd14f71427d1e84f3dd0314c0f7b2291e5b200ac8c7c3b925 : U256) d48.head d48.data (by rd_ov)
  have d49 := d48.next 33 rfl
  have r50 := r49.dup5 d49.head (by rd_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.push1 (64 : U256) d50.head d50.data (by rd_ov)
  have d51 := d50.next 2 rfl
  have r52 := r51.mloadHolds d51.head hm579
  have d52 := d51.next 1 rfl
  have r53 := r52.push2 (589 : U256) d52.head d52.data (by rd_ov)
  have d53 := d52.next 3 rfl
  have r54 := r53.swap2 d53.head
  have d54 := d53.next 1 rfl
  have r55 := r54.swap1 d54.head
  have d55 := d54.next 1 rfl
  have r56 := r55.push2 (2073 : U256) d55.head d55.data (by rd_ov)
  have d56 := d55.next 3 rfl
  have r57 := r56.jump d56.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2073) rfl rfl)
  exact ⟨_, by omega, r57⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_370_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb433 kb492 : ByteArray} {m579 : U256}
    (hstack : R.length + 10 ≤ 1024)
    (hk433 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (1 : U256)) 0 kb433)
    (hks433 : kb433.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (hk492 : Holds (writeWord (writeWord (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (1 : U256)) (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x1))) ((32 : U256) + (0 : U256)) (keccak kb433)) 0 kb492)
    (hks492 : kb492.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (hstatic : msg.isStatic = false)
    (hm579 : Holds (writeWord (writeWord (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (1 : U256)) (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x1))) ((32 : U256) + (0 : U256)) (keccak kb433)) 64 (wordBytes m579))
    (h : RD fork erc20Bytecode msg g e0 370 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2073 (erc20_block_370_stack (msg := msg) (x0 := x0) (x1 := x1) (R := R) (m579 := m579)) (erc20_block_370_memory (msg := msg) (mem := mem) (x1 := x1) (kb433 := kb433)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb492)) x0) C' := by
  obtain ⟨C, -, h⟩ := erc20_block_370 hF hstack hk433 hks433 hk492 hks492 hstatic hm579 h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `erc20_block_589`. -/
abbrev erc20_block_589_stack {R : List U256} : List U256 :=
  ((1 : U256) :: R)

/-- Final memory for bytecode block summary `erc20_block_589`. -/
abbrev erc20_block_589_memory {mem : ByteArray} {x0 : U256} {m592 : U256} : ByteArray :=
  (grow mem [(m592, (x0 - m592))])

/-- Automatically generated RD summary for bytecode block at pc 589. -/
theorem erc20_block_589 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 : U256} {R : List U256} {m592 : U256}
    (hstack : R.length + 10 ≤ 1024)
    (hm592 : Holds mem 64 (wordBytes m592))
    (hstatic : msg.isStatic = false)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x7.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 589 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 x7.toNat (erc20_block_589_stack (R := R)) (erc20_block_589_memory (mem := mem) (x0 := x0) (m592 := m592)) rdata st (C + (45 + logCost 3 (x0 - m592) + growCost mem [(m592, (x0 - m592))])) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 589) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm592
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap2 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.log3 d7.head hstatic
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (1 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.swap1 d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.pop d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.swap3 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.swap2 d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.pop d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.pop d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.jump d15.head hvalid
  exact RD.normalizeCounters r16 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_589_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 : U256} {R : List U256} {m592 : U256}
    (hstack : R.length + 10 ≤ 1024)
    (hm592 : Holds mem 64 (wordBytes m592))
    (hstatic : msg.isStatic = false)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x7.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 589 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x7.toNat (erc20_block_589_stack (R := R)) (erc20_block_589_memory (mem := mem) (x0 := x0) (m592 := m592)) rdata st C' := by
  exact RD.pack (erc20_block_589 hF hstack hm592 hstatic hvalid h)

/-- Final stack for bytecode block summary `erc20_block_607`. -/
abbrev erc20_block_607_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {R : List U256} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256))) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 607. -/
theorem erc20_block_607 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x0.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 607 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork erc20Bytecode msg g e0 x0.toNat (erc20_block_607_stack (msg := msg) (st := st) (x0 := x0) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 607) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (2 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.jump d4.head hvalid
  exact ⟨_, by omega, r5⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_607_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x0.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 607 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x0.toNat (erc20_block_607_stack (msg := msg) (st := st) (x0 := x0) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := erc20_block_607 hF hstack hvalid h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `erc20_block_613_taken`. -/
abbrev erc20_block_613_taken_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {x1 : U256} {x2 : U256} {R : List U256} {kb735 : ByteArray} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb735))) :: (0 : U256) :: x0 :: x1 :: x2 :: R)

/-- Final memory for bytecode block summary `erc20_block_613_taken`. -/
abbrev erc20_block_613_taken_memory {msg : Message fork} {mem : ByteArray} {x2 : U256} {kb676 : ByteArray} : ByteArray :=
  (writeWord (writeWord (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x2))) ((32 : U256) + (0 : U256)) (1 : U256)) (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (keccak kb676))

/-- Automatically generated RD summary for bytecode block at pc 613. -/
theorem erc20_block_613_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256} {kb676 kb735 : ByteArray}
    (hstack : R.length + 9 ≤ 1024)
    (hk676 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x2))) ((32 : U256) + (0 : U256)) (1 : U256)) 0 kb676)
    (hks676 : kb676.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (hk735 : Holds (writeWord (writeWord (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x2))) ((32 : U256) + (0 : U256)) (1 : U256)) (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (keccak kb676)) 0 kb735)
    (hks735 : kb735.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (hcond : (isZero (lessThan (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb735))) x0)) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 613 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork erc20Bytecode msg g e0 805 (erc20_block_613_taken_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (x2 := x2) (R := R) (kb735 := kb735)) (erc20_block_613_taken_memory (msg := msg) (mem := mem) (x2 := x2) (kb676 := kb676)) rdata st C' := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 613) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (1 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push0 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup7 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 21 rfl
  have r8 := r7.and d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 21 rfl
  have r10 := r9.and d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (32 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.add d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.dup2 d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.mstoreW d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (32 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.add d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.push0 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.keccakHolds d20.head hk676 hks676 rfl
  have d21 := d20.next 1 rfl
  have r22 := r21.push0 d21.head (by rd_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.caller d22.head (by rd_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d23.head d23.data (by rd_ov)
  have d24 := d23.next 21 rfl
  have r25 := r24.and d24.head
  have d25 := d24.next 1 rfl
  have r26 := r25.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d25.head d25.data (by rd_ov)
  have d26 := d25.next 21 rfl
  have r27 := r26.and d26.head
  have d27 := d26.next 1 rfl
  have r28 := r27.dup2 d27.head (by rd_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.mstoreW d28.head
  have d29 := d28.next 1 rfl
  have r30 := r29.push1 (32 : U256) d29.head d29.data (by rd_ov)
  have d30 := d29.next 2 rfl
  have r31 := r30.add d30.head
  have d31 := d30.next 1 rfl
  have r32 := r31.swap1 d31.head
  have d32 := d31.next 1 rfl
  have r33 := r32.dup2 d32.head (by rd_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.mstoreW d33.head
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (32 : U256) d34.head d34.data (by rd_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.add d35.head
  have d36 := d35.next 1 rfl
  have r37 := r36.push0 d36.head (by rd_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.keccakHolds d37.head hk735 hks735 rfl
  have d38 := d37.next 1 rfl
  obtain ⟨C1, hC1, r39⟩ := r38.sload d38.head (by rd_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.swap1 d39.head
  have d40 := d39.next 1 rfl
  have r41 := r40.pop d40.head
  have d41 := d40.next 1 rfl
  have r42 := r41.dup3 d41.head (by rd_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.dup2 d42.head (by rd_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.lt d43.head
  have d44 := d43.next 1 rfl
  have r45 := r44.iszero d44.head
  have d45 := d44.next 1 rfl
  have r46 := r45.push2 (805 : U256) d45.head d45.data (by rd_ov)
  have d46 := d45.next 3 rfl
  have r47 := r46.jumpiT d46.head hcond (Examples.ERC20.Bytecode.jumpdest_code (t := 805) rfl rfl)
  exact ⟨_, by omega, r47⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_613_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256} {kb676 kb735 : ByteArray}
    (hstack : R.length + 9 ≤ 1024)
    (hk676 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x2))) ((32 : U256) + (0 : U256)) (1 : U256)) 0 kb676)
    (hks676 : kb676.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (hk735 : Holds (writeWord (writeWord (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x2))) ((32 : U256) + (0 : U256)) (1 : U256)) (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (keccak kb676)) 0 kb735)
    (hks735 : kb735.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (hcond : (isZero (lessThan (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb735))) x0)) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 613 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 805 (erc20_block_613_taken_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (x2 := x2) (R := R) (kb735 := kb735)) (erc20_block_613_taken_memory (msg := msg) (mem := mem) (x2 := x2) (kb676 := kb676)) rdata st C' := by
  obtain ⟨C, -, h⟩ := erc20_block_613_taken hF hstack hk676 hks676 hk735 hks735 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `erc20_block_613_fallthrough`. -/
abbrev erc20_block_613_fallthrough_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {x1 : U256} {x2 : U256} {R : List U256} {kb735 : ByteArray} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb735))) :: (0 : U256) :: x0 :: x1 :: x2 :: R)

/-- Final memory for bytecode block summary `erc20_block_613_fallthrough`. -/
abbrev erc20_block_613_fallthrough_memory {msg : Message fork} {mem : ByteArray} {x2 : U256} {kb676 : ByteArray} : ByteArray :=
  (writeWord (writeWord (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x2))) ((32 : U256) + (0 : U256)) (1 : U256)) (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (keccak kb676))

/-- Automatically generated RD summary for bytecode block at pc 613. -/
theorem erc20_block_613_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256} {kb676 kb735 : ByteArray}
    (hstack : R.length + 9 ≤ 1024)
    (hk676 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x2))) ((32 : U256) + (0 : U256)) (1 : U256)) 0 kb676)
    (hks676 : kb676.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (hk735 : Holds (writeWord (writeWord (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x2))) ((32 : U256) + (0 : U256)) (1 : U256)) (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (keccak kb676)) 0 kb735)
    (hks735 : kb735.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (hcond : (isZero (lessThan (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb735))) x0)) = 0)
    (h : RD fork erc20Bytecode msg g e0 613 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork erc20Bytecode msg g e0 747 (erc20_block_613_fallthrough_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (x2 := x2) (R := R) (kb735 := kb735)) (erc20_block_613_fallthrough_memory (msg := msg) (mem := mem) (x2 := x2) (kb676 := kb676)) rdata st C' := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 613) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (1 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push0 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup7 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 21 rfl
  have r8 := r7.and d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 21 rfl
  have r10 := r9.and d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (32 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.add d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.dup2 d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.mstoreW d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (32 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.add d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.push0 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.keccakHolds d20.head hk676 hks676 rfl
  have d21 := d20.next 1 rfl
  have r22 := r21.push0 d21.head (by rd_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.caller d22.head (by rd_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d23.head d23.data (by rd_ov)
  have d24 := d23.next 21 rfl
  have r25 := r24.and d24.head
  have d25 := d24.next 1 rfl
  have r26 := r25.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d25.head d25.data (by rd_ov)
  have d26 := d25.next 21 rfl
  have r27 := r26.and d26.head
  have d27 := d26.next 1 rfl
  have r28 := r27.dup2 d27.head (by rd_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.mstoreW d28.head
  have d29 := d28.next 1 rfl
  have r30 := r29.push1 (32 : U256) d29.head d29.data (by rd_ov)
  have d30 := d29.next 2 rfl
  have r31 := r30.add d30.head
  have d31 := d30.next 1 rfl
  have r32 := r31.swap1 d31.head
  have d32 := d31.next 1 rfl
  have r33 := r32.dup2 d32.head (by rd_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.mstoreW d33.head
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (32 : U256) d34.head d34.data (by rd_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.add d35.head
  have d36 := d35.next 1 rfl
  have r37 := r36.push0 d36.head (by rd_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.keccakHolds d37.head hk735 hks735 rfl
  have d38 := d37.next 1 rfl
  obtain ⟨C1, hC1, r39⟩ := r38.sload d38.head (by rd_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.swap1 d39.head
  have d40 := d39.next 1 rfl
  have r41 := r40.pop d40.head
  have d41 := d40.next 1 rfl
  have r42 := r41.dup3 d41.head (by rd_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.dup2 d42.head (by rd_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.lt d43.head
  have d44 := d43.next 1 rfl
  have r45 := r44.iszero d44.head
  have d45 := d44.next 1 rfl
  have r46 := r45.push2 (805 : U256) d45.head d45.data (by rd_ov)
  have d46 := d45.next 3 rfl
  have r47 := r46.jumpiNT d46.head hcond
  exact ⟨_, by omega, r47⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_613_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256} {kb676 kb735 : ByteArray}
    (hstack : R.length + 9 ≤ 1024)
    (hk676 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x2))) ((32 : U256) + (0 : U256)) (1 : U256)) 0 kb676)
    (hks676 : kb676.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (hk735 : Holds (writeWord (writeWord (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x2))) ((32 : U256) + (0 : U256)) (1 : U256)) (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (keccak kb676)) 0 kb735)
    (hks735 : kb735.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (hcond : (isZero (lessThan (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb735))) x0)) = 0)
    (h : RD fork erc20Bytecode msg g e0 613 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 747 (erc20_block_613_fallthrough_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (x2 := x2) (R := R) (kb735 := kb735)) (erc20_block_613_fallthrough_memory (msg := msg) (mem := mem) (x2 := x2) (kb676 := kb676)) rdata st C' := by
  obtain ⟨C, -, h⟩ := erc20_block_613_fallthrough hF hstack hk676 hks676 hk735 hks735 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `erc20_block_747`. -/
abbrev erc20_block_747_stack {R : List U256} {m749 : U256} : List U256 :=
  (((4 : U256) + m749) :: (796 : U256) :: R)

/-- Final memory for bytecode block summary `erc20_block_747`. -/
abbrev erc20_block_747_memory {mem : ByteArray} {m749 : U256} : ByteArray :=
  (writeWord mem m749 (0x8c379a000000000000000000000000000000000000000000000000000000000 : U256))

/-- Automatically generated RD summary for bytecode block at pc 747. -/
theorem erc20_block_747 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m749 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm749 : Holds mem 64 (wordBytes m749))
    (h : RD fork erc20Bytecode msg g e0 747 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2373 (erc20_block_747_stack (R := R) (m749 := m749)) (erc20_block_747_memory (mem := mem) (m749 := m749)) rdata st (C + (38 + growCost mem [(m749, 32)])) := by
  have r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code hF (t := 613) rfl).drop 47 747 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mloadHolds d1.head hm749
  have d2 := d1.next 1 rfl
  have r3 := r2.push32 (0x8c379a000000000000000000000000000000000000000000000000000000000 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 33 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.mstoreW d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (4 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.add d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (796 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.swap1 d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (2373 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jump d10.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2373) rfl rfl)
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_747_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m749 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm749 : Holds mem 64 (wordBytes m749))
    (h : RD fork erc20Bytecode msg g e0 747 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2373 (erc20_block_747_stack (R := R) (m749 := m749)) (erc20_block_747_memory (mem := mem) (m749 := m749)) rdata st C' := by
  exact RD.pack (erc20_block_747 hF hstack hm749 h)

/-- Automatically generated RD summary for bytecode block at pc 796. -/
theorem erc20_block_796 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m799 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm799 : Holds mem 64 (wordBytes m799))
    (h : RD fork erc20Bytecode msg g e0 796 (x0 :: R) mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 796) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm799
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

/-- Final memory for bytecode block summary `erc20_block_805_taken`. -/
abbrev erc20_block_805_taken_memory {mem : ByteArray} {x4 : U256} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x4))) ((32 : U256) + (0 : U256)) (0 : U256))

/-- Automatically generated RD summary for bytecode block at pc 805. -/
theorem erc20_block_805_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256} {kb866 : ByteArray}
    (hstack : R.length + 10 ≤ 1024)
    (hk866 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x4))) ((32 : U256) + (0 : U256)) (0 : U256)) 0 kb866)
    (hks866 : kb866.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (hcond : (isZero (lessThan (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb866))) x2)) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 805 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork erc20Bytecode msg g e0 932 (x0 :: x1 :: x2 :: x3 :: x4 :: R) (erc20_block_805_taken_memory (mem := mem) (x4 := x4)) rdata st C' := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 805) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup8 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 21 rfl
  have r7 := r6.and d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 21 rfl
  have r9 := r8.and d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.dup2 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.mstoreW d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (32 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.add d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.dup2 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.mstoreW d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (32 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.add d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.push0 d18.head (by rd_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.keccakHolds d19.head hk866 hks866 rfl
  have d20 := d19.next 1 rfl
  obtain ⟨C1, hC1, r21⟩ := r20.sload d20.head (by rd_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.lt d21.head
  have d22 := d21.next 1 rfl
  have r23 := r22.iszero d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.push2 (932 : U256) d23.head d23.data (by rd_ov)
  have d24 := d23.next 3 rfl
  have r25 := r24.jumpiT d24.head hcond (Examples.ERC20.Bytecode.jumpdest_code (t := 932) rfl rfl)
  exact ⟨_, by omega, r25⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_805_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256} {kb866 : ByteArray}
    (hstack : R.length + 10 ≤ 1024)
    (hk866 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x4))) ((32 : U256) + (0 : U256)) (0 : U256)) 0 kb866)
    (hks866 : kb866.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (hcond : (isZero (lessThan (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb866))) x2)) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 805 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 932 (x0 :: x1 :: x2 :: x3 :: x4 :: R) (erc20_block_805_taken_memory (mem := mem) (x4 := x4)) rdata st C' := by
  obtain ⟨C, -, h⟩ := erc20_block_805_taken hF hstack hk866 hks866 hcond h
  exact ⟨C, h⟩

/-- Final memory for bytecode block summary `erc20_block_805_fallthrough`. -/
abbrev erc20_block_805_fallthrough_memory {mem : ByteArray} {x4 : U256} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x4))) ((32 : U256) + (0 : U256)) (0 : U256))

/-- Automatically generated RD summary for bytecode block at pc 805. -/
theorem erc20_block_805_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256} {kb866 : ByteArray}
    (hstack : R.length + 10 ≤ 1024)
    (hk866 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x4))) ((32 : U256) + (0 : U256)) (0 : U256)) 0 kb866)
    (hks866 : kb866.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (hcond : (isZero (lessThan (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb866))) x2)) = 0)
    (h : RD fork erc20Bytecode msg g e0 805 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork erc20Bytecode msg g e0 874 (x0 :: x1 :: x2 :: x3 :: x4 :: R) (erc20_block_805_fallthrough_memory (mem := mem) (x4 := x4)) rdata st C' := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 805) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup8 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 21 rfl
  have r7 := r6.and d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 21 rfl
  have r9 := r8.and d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.dup2 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.mstoreW d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (32 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.add d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.dup2 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.mstoreW d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (32 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.add d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.push0 d18.head (by rd_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.keccakHolds d19.head hk866 hks866 rfl
  have d20 := d19.next 1 rfl
  obtain ⟨C1, hC1, r21⟩ := r20.sload d20.head (by rd_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.lt d21.head
  have d22 := d21.next 1 rfl
  have r23 := r22.iszero d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.push2 (932 : U256) d23.head d23.data (by rd_ov)
  have d24 := d23.next 3 rfl
  have r25 := r24.jumpiNT d24.head hcond
  exact ⟨_, by omega, r25⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_805_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256} {kb866 : ByteArray}
    (hstack : R.length + 10 ≤ 1024)
    (hk866 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x4))) ((32 : U256) + (0 : U256)) (0 : U256)) 0 kb866)
    (hks866 : kb866.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (hcond : (isZero (lessThan (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb866))) x2)) = 0)
    (h : RD fork erc20Bytecode msg g e0 805 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 874 (x0 :: x1 :: x2 :: x3 :: x4 :: R) (erc20_block_805_fallthrough_memory (mem := mem) (x4 := x4)) rdata st C' := by
  obtain ⟨C, -, h⟩ := erc20_block_805_fallthrough hF hstack hk866 hks866 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `erc20_block_874`. -/
abbrev erc20_block_874_stack {R : List U256} {m876 : U256} : List U256 :=
  (((4 : U256) + m876) :: (923 : U256) :: R)

/-- Final memory for bytecode block summary `erc20_block_874`. -/
abbrev erc20_block_874_memory {mem : ByteArray} {m876 : U256} : ByteArray :=
  (writeWord mem m876 (0x8c379a000000000000000000000000000000000000000000000000000000000 : U256))

/-- Automatically generated RD summary for bytecode block at pc 874. -/
theorem erc20_block_874 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m876 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm876 : Holds mem 64 (wordBytes m876))
    (h : RD fork erc20Bytecode msg g e0 874 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2477 (erc20_block_874_stack (R := R) (m876 := m876)) (erc20_block_874_memory (mem := mem) (m876 := m876)) rdata st (C + (38 + growCost mem [(m876, 32)])) := by
  have r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code hF (t := 805) rfl).drop 25 874 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mloadHolds d1.head hm876
  have d2 := d1.next 1 rfl
  have r3 := r2.push32 (0x8c379a000000000000000000000000000000000000000000000000000000000 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 33 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.mstoreW d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (4 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.add d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (923 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.swap1 d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (2477 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jump d10.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2477) rfl rfl)
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_874_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m876 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm876 : Holds mem 64 (wordBytes m876))
    (h : RD fork erc20Bytecode msg g e0 874 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2477 (erc20_block_874_stack (R := R) (m876 := m876)) (erc20_block_874_memory (mem := mem) (m876 := m876)) rdata st C' := by
  exact RD.pack (erc20_block_874 hF hstack hm876 h)

/-- Automatically generated RD summary for bytecode block at pc 923. -/
theorem erc20_block_923 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m926 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm926 : Holds mem 64 (wordBytes m926))
    (h : RD fork erc20Bytecode msg g e0 923 (x0 :: R) mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 923) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm926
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

/-- Final stack for bytecode block summary `erc20_block_932`. -/
abbrev erc20_block_932_stack {x0 : U256} {x1 : U256} {x2 : U256} {R : List U256} : List U256 :=
  (x0 :: x2 :: (944 : U256) :: x0 :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 932. -/
theorem erc20_block_932 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 932 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2552 (erc20_block_932_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st (C + (27)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 932) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (944 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.swap2 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (2552 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2552) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_932_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 932 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2552 (erc20_block_932_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_932 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_944`. -/
abbrev erc20_block_944_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {x5 : U256} {R : List U256} {kb1064 : ByteArray} {kb1129 : ByteArray} : List U256 :=
  ((1143 : U256) :: ((sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb1064)) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb1129))) :: x3 :: (0 : U256) :: (keccak kb1129) :: x3 :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `erc20_block_944`. -/
abbrev erc20_block_944_memory {msg : Message fork} {mem : ByteArray} {x5 : U256} {kb1005 : ByteArray} : ByteArray :=
  (writeWord (writeWord (writeWord (writeWord (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x5))) ((32 : U256) + (0 : U256)) (1 : U256)) (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (keccak kb1005)) (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x5))) ((32 : U256) + (0 : U256)) (0 : U256))

/-- Automatically generated RD summary for bytecode block at pc 944. -/
theorem erc20_block_944 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256} {kb1005 kb1064 kb1129 : ByteArray}
    (hstack : R.length + 11 ≤ 1024)
    (hk1005 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x5))) ((32 : U256) + (0 : U256)) (1 : U256)) 0 kb1005)
    (hks1005 : kb1005.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (hk1064 : Holds (writeWord (writeWord (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x5))) ((32 : U256) + (0 : U256)) (1 : U256)) (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (keccak kb1005)) 0 kb1064)
    (hks1064 : kb1064.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (hstatic : msg.isStatic = false)
    (hk1129 : Holds (writeWord (writeWord (writeWord (writeWord (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x5))) ((32 : U256) + (0 : U256)) (1 : U256)) (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (keccak kb1005)) (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x5))) ((32 : U256) + (0 : U256)) (0 : U256)) 0 kb1129)
    (hks1129 : kb1129.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (h : RD fork erc20Bytecode msg g e0 944 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork erc20Bytecode msg g e0 1137 (erc20_block_944_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R) (kb1064 := kb1064) (kb1129 := kb1129)) (erc20_block_944_memory (msg := msg) (mem := mem) (x5 := x5) (kb1005 := kb1005)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb1064)) x0) C' := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 944) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup8 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 21 rfl
  have r6 := r5.and d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 21 rfl
  have r8 := r7.and d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.dup2 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.mstoreW d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (32 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.add d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.swap1 d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.dup2 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.mstoreW d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (32 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.add d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push0 d17.head (by rd_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.keccakHolds d18.head hk1005 hks1005 rfl
  have d19 := d18.next 1 rfl
  have r20 := r19.push0 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.caller d20.head (by rd_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d21.head d21.data (by rd_ov)
  have d22 := d21.next 21 rfl
  have r23 := r22.and d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d23.head d23.data (by rd_ov)
  have d24 := d23.next 21 rfl
  have r25 := r24.and d24.head
  have d25 := d24.next 1 rfl
  have r26 := r25.dup2 d25.head (by rd_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.mstoreW d26.head
  have d27 := d26.next 1 rfl
  have r28 := r27.push1 (32 : U256) d27.head d27.data (by rd_ov)
  have d28 := d27.next 2 rfl
  have r29 := r28.add d28.head
  have d29 := d28.next 1 rfl
  have r30 := r29.swap1 d29.head
  have d30 := d29.next 1 rfl
  have r31 := r30.dup2 d30.head (by rd_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.mstoreW d31.head
  have d32 := d31.next 1 rfl
  have r33 := r32.push1 (32 : U256) d32.head d32.data (by rd_ov)
  have d33 := d32.next 2 rfl
  have r34 := r33.add d33.head
  have d34 := d33.next 1 rfl
  have r35 := r34.push0 d34.head (by rd_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.keccakHolds d35.head hk1064 hks1064 rfl
  have d36 := d35.next 1 rfl
  have r37 := r36.dup2 d36.head (by rd_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.swap1 d37.head
  have d38 := d37.next 1 rfl
  obtain ⟨C1, hC1, r39⟩ := r38.sstore d38.head hstatic
  have d39 := d38.next 1 rfl
  have r40 := r39.pop d39.head
  have d40 := d39.next 1 rfl
  have r41 := r40.dup3 d40.head (by rd_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.push0 d41.head (by rd_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.push0 d42.head (by rd_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.dup8 d43.head (by rd_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d44.head d44.data (by rd_ov)
  have d45 := d44.next 21 rfl
  have r46 := r45.and d45.head
  have d46 := d45.next 1 rfl
  have r47 := r46.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d46.head d46.data (by rd_ov)
  have d47 := d46.next 21 rfl
  have r48 := r47.and d47.head
  have d48 := d47.next 1 rfl
  have r49 := r48.dup2 d48.head (by rd_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.mstoreW d49.head
  have d50 := d49.next 1 rfl
  have r51 := r50.push1 (32 : U256) d50.head d50.data (by rd_ov)
  have d51 := d50.next 2 rfl
  have r52 := r51.add d51.head
  have d52 := d51.next 1 rfl
  have r53 := r52.swap1 d52.head
  have d53 := d52.next 1 rfl
  have r54 := r53.dup2 d53.head (by rd_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.mstoreW d54.head
  have d55 := d54.next 1 rfl
  have r56 := r55.push1 (32 : U256) d55.head d55.data (by rd_ov)
  have d56 := d55.next 2 rfl
  have r57 := r56.add d56.head
  have d57 := d56.next 1 rfl
  have r58 := r57.push0 d57.head (by rd_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.keccakHolds d58.head hk1129 hks1129 rfl
  have d59 := d58.next 1 rfl
  have r60 := r59.push0 d59.head (by rd_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.dup3 d60.head (by rd_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.dup3 d61.head (by rd_ov)
  have d62 := d61.next 1 rfl
  obtain ⟨C2, hC2, r63⟩ := r62.sload d62.head (by rd_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.push2 (1143 : U256) d63.head d63.data (by rd_ov)
  exact ⟨_, by omega, r64⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_944_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256} {kb1005 kb1064 kb1129 : ByteArray}
    (hstack : R.length + 11 ≤ 1024)
    (hk1005 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x5))) ((32 : U256) + (0 : U256)) (1 : U256)) 0 kb1005)
    (hks1005 : kb1005.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (hk1064 : Holds (writeWord (writeWord (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x5))) ((32 : U256) + (0 : U256)) (1 : U256)) (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (keccak kb1005)) 0 kb1064)
    (hks1064 : kb1064.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (hstatic : msg.isStatic = false)
    (hk1129 : Holds (writeWord (writeWord (writeWord (writeWord (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x5))) ((32 : U256) + (0 : U256)) (1 : U256)) (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (keccak kb1005)) (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x5))) ((32 : U256) + (0 : U256)) (0 : U256)) 0 kb1129)
    (hks1129 : kb1129.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (h : RD fork erc20Bytecode msg g e0 944 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1137 (erc20_block_944_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R) (kb1064 := kb1064) (kb1129 := kb1129)) (erc20_block_944_memory (msg := msg) (mem := mem) (x5 := x5) (kb1005 := kb1005)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb1064)) x0) C' := by
  obtain ⟨C, -, h⟩ := erc20_block_944 hF hstack hk1005 hks1005 hk1064 hks1064 hstatic hk1129 hks1129 h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `erc20_block_1137`. -/
abbrev erc20_block_1137_stack {x0 : U256} {x1 : U256} {x2 : U256} {R : List U256} : List U256 :=
  (x1 :: x2 :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1137. -/
theorem erc20_block_1137 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 1137 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2552 (erc20_block_1137_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st (C + (17)) := by
  have r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code hF (t := 944) rfl).drop 64 1137 rfl
  have r1 := r0.swap2 d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (2552 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jump d3.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2552) rfl rfl)
  exact RD.normalizeCounters r4 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1137_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 1137 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2552 (erc20_block_1137_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_1137 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_1143`. -/
abbrev erc20_block_1143_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {x2 : U256} {x4 : U256} {x5 : U256} {x6 : U256} {x7 : U256} {R : List U256} {kb1211 : ByteArray} : List U256 :=
  (((sstoreState st msg.currentTarget (U256.toBeBytes x2) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb1211))) :: x6 :: (1225 : U256) :: (0 : U256) :: (keccak kb1211) :: x6 :: x4 :: x5 :: x6 :: x7 :: R)

/-- Final memory for bytecode block summary `erc20_block_1143`. -/
abbrev erc20_block_1143_memory {mem : ByteArray} {x7 : U256} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x7))) ((32 : U256) + (0 : U256)) (0 : U256))

/-- Automatically generated RD summary for bytecode block at pc 1143. -/
theorem erc20_block_1143 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 : U256} {R : List U256} {kb1211 : ByteArray}
    (hstack : R.length + 11 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hk1211 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x7))) ((32 : U256) + (0 : U256)) (0 : U256)) 0 kb1211)
    (hks1211 : kb1211.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (h : RD fork erc20Bytecode msg g e0 1143 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork erc20Bytecode msg g e0 2603 (erc20_block_1143_stack (msg := msg) (st := st) (x0 := x0) (x2 := x2) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R) (kb1211 := kb1211)) (erc20_block_1143_memory (mem := mem) (x7 := x7)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes x2) x0) C' := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1143) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap3 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  obtain ⟨C1, hC1, r7⟩ := r6.sstore d6.head hstatic
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.dup3 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push0 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push0 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup7 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 21 rfl
  have r14 := r13.and d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 21 rfl
  have r16 := r15.and d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.dup2 d16.head (by rd_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.mstoreW d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (32 : U256) d18.head d18.data (by rd_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.add d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.swap1 d20.head
  have d21 := d20.next 1 rfl
  have r22 := r21.dup2 d21.head (by rd_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.mstoreW d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.push1 (32 : U256) d23.head d23.data (by rd_ov)
  have d24 := d23.next 2 rfl
  have r25 := r24.add d24.head
  have d25 := d24.next 1 rfl
  have r26 := r25.push0 d25.head (by rd_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.keccakHolds d26.head hk1211 hks1211 rfl
  have d27 := d26.next 1 rfl
  have r28 := r27.push0 d27.head (by rd_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.dup3 d28.head (by rd_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.dup3 d29.head (by rd_ov)
  have d30 := d29.next 1 rfl
  obtain ⟨C2, hC2, r31⟩ := r30.sload d30.head (by rd_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.push2 (1225 : U256) d31.head d31.data (by rd_ov)
  have d32 := d31.next 3 rfl
  have r33 := r32.swap2 d32.head
  have d33 := d32.next 1 rfl
  have r34 := r33.swap1 d33.head
  have d34 := d33.next 1 rfl
  have r35 := r34.push2 (2603 : U256) d34.head d34.data (by rd_ov)
  have d35 := d34.next 3 rfl
  have r36 := r35.jump d35.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2603) rfl rfl)
  exact ⟨_, by omega, r36⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1143_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 : U256} {R : List U256} {kb1211 : ByteArray}
    (hstack : R.length + 11 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hk1211 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x7))) ((32 : U256) + (0 : U256)) (0 : U256)) 0 kb1211)
    (hks1211 : kb1211.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (h : RD fork erc20Bytecode msg g e0 1143 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2603 (erc20_block_1143_stack (msg := msg) (st := st) (x0 := x0) (x2 := x2) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R) (kb1211 := kb1211)) (erc20_block_1143_memory (mem := mem) (x7 := x7)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes x2) x0) C' := by
  obtain ⟨C, -, h⟩ := erc20_block_1143 hF hstack hstatic hk1211 hks1211 h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `erc20_block_1225`. -/
abbrev erc20_block_1225_stack {x4 : U256} {x5 : U256} {x6 : U256} {x7 : U256} {x8 : U256} {R : List U256} {m1315 : U256} : List U256 :=
  (m1315 :: x6 :: (1325 : U256) :: (0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef : U256) :: (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x8) :: (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x7) :: x4 :: x5 :: x6 :: x7 :: x8 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1225. -/
theorem erc20_block_1225 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : U256} {R : List U256} {m1315 : U256}
    (hstack : R.length + 12 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hm1315 : Holds mem 64 (wordBytes m1315))
    (h : RD fork erc20Bytecode msg g e0 1225 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork erc20Bytecode msg g e0 2073 (erc20_block_1225_stack (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R) (m1315 := m1315)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x2) x0) C' := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1225) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap3 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  obtain ⟨C1, hC1, r7⟩ := r6.sstore d6.head hstatic
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.dup4 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 21 rfl
  have r11 := r10.and d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.dup6 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 21 rfl
  have r14 := r13.and d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.push32 (0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 33 rfl
  have r16 := r15.dup6 d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (64 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.mloadHolds d17.head hm1315
  have d18 := d17.next 1 rfl
  have r19 := r18.push2 (1325 : U256) d18.head d18.data (by rd_ov)
  have d19 := d18.next 3 rfl
  have r20 := r19.swap2 d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.swap1 d20.head
  have d21 := d20.next 1 rfl
  have r22 := r21.push2 (2073 : U256) d21.head d21.data (by rd_ov)
  have d22 := d21.next 3 rfl
  have r23 := r22.jump d22.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2073) rfl rfl)
  exact ⟨_, by omega, r23⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1225_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : U256} {R : List U256} {m1315 : U256}
    (hstack : R.length + 12 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hm1315 : Holds mem 64 (wordBytes m1315))
    (h : RD fork erc20Bytecode msg g e0 1225 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2073 (erc20_block_1225_stack (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R) (m1315 := m1315)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x2) x0) C' := by
  obtain ⟨C, -, h⟩ := erc20_block_1225 hF hstack hstatic hm1315 h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `erc20_block_1325`. -/
abbrev erc20_block_1325_stack {R : List U256} : List U256 :=
  ((1 : U256) :: R)

/-- Final memory for bytecode block summary `erc20_block_1325`. -/
abbrev erc20_block_1325_memory {mem : ByteArray} {x0 : U256} {m1328 : U256} : ByteArray :=
  (grow mem [(m1328, (x0 - m1328))])

/-- Automatically generated RD summary for bytecode block at pc 1325. -/
theorem erc20_block_1325 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : U256} {R : List U256} {m1328 : U256}
    (hstack : R.length + 12 ≤ 1024)
    (hm1328 : Holds mem 64 (wordBytes m1328))
    (hstatic : msg.isStatic = false)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x9.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 1325 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 x9.toNat (erc20_block_1325_stack (R := R)) (erc20_block_1325_memory (mem := mem) (x0 := x0) (m1328 := m1328)) rdata st (C + (49 + logCost 3 (x0 - m1328) + growCost mem [(m1328, (x0 - m1328))])) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1325) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm1328
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap2 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.log3 d7.head hstatic
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (1 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.swap2 d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.pop d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.pop d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.swap4 d12.head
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
theorem erc20_block_1325_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : U256} {R : List U256} {m1328 : U256}
    (hstack : R.length + 12 ≤ 1024)
    (hm1328 : Holds mem 64 (wordBytes m1328))
    (hstatic : msg.isStatic = false)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x9.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 1325 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x9.toNat (erc20_block_1325_stack (R := R)) (erc20_block_1325_memory (mem := mem) (x0 := x0) (m1328 := m1328)) rdata st C' := by
  exact RD.pack (erc20_block_1325 hF hstack hm1328 hstatic hvalid h)

/-- Final stack for bytecode block summary `erc20_block_1345`. -/
abbrev erc20_block_1345_stack {msg : Message fork} {st : TransactionState} {x1 : U256} {R : List U256} {kb1356 : ByteArray} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb1356))) :: x1 :: R)

/-- Final memory for bytecode block summary `erc20_block_1345`. -/
abbrev erc20_block_1345_memory {mem : ByteArray} {x0 : U256} : ByteArray :=
  (writeWord (writeWord mem (32 : U256) (0 : U256)) (0 : U256) x0)

/-- Automatically generated RD summary for bytecode block at pc 1345. -/
theorem erc20_block_1345 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb1356 : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hk1356 : Holds (writeWord (writeWord mem (32 : U256) (0 : U256)) (0 : U256) x0) 0 kb1356)
    (hks1356 : kb1356.size = 64)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x1.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 1345 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork erc20Bytecode msg g e0 x1.toNat (erc20_block_1345_stack (msg := msg) (st := st) (x1 := x1) (R := R) (kb1356 := kb1356)) (erc20_block_1345_memory (mem := mem) (x0 := x0)) rdata st C' := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1345) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (32 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.mstoreW d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push0 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (64 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push0 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.keccakHolds d9.head hk1356 hks1356 rfl
  have d10 := d9.next 1 rfl
  have r11 := r10.push0 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap2 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.pop d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.pop d14.head
  have d15 := d14.next 1 rfl
  obtain ⟨C1, hC1, r16⟩ := r15.sload d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup2 d16.head (by rd_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.jump d17.head hvalid
  exact ⟨_, by omega, r18⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1345_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb1356 : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hk1356 : Holds (writeWord (writeWord mem (32 : U256) (0 : U256)) (0 : U256) x0) 0 kb1356)
    (hks1356 : kb1356.size = 64)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x1.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 1345 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x1.toNat (erc20_block_1345_stack (msg := msg) (st := st) (x1 := x1) (R := R) (kb1356 := kb1356)) (erc20_block_1345_memory (mem := mem) (x0 := x0)) rdata st C' := by
  obtain ⟨C, -, h⟩ := erc20_block_1345 hF hstack hk1356 hks1356 hvalid h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `erc20_block_1365_taken`. -/
abbrev erc20_block_1365_taken_stack {x0 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: x0 :: R)

/-- Final memory for bytecode block summary `erc20_block_1365_taken`. -/
abbrev erc20_block_1365_taken_memory {msg : Message fork} {mem : ByteArray} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (0 : U256))

/-- Automatically generated RD summary for bytecode block at pc 1365. -/
theorem erc20_block_1365_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {kb1427 : ByteArray}
    (hstack : R.length + 7 ≤ 1024)
    (hk1427 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (0 : U256)) 0 kb1427)
    (hks1427 : kb1427.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (hcond : (isZero (lessThan (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb1427))) x0)) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 1365 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork erc20Bytecode msg g e0 1493 (erc20_block_1365_taken_stack (x0 := x0) (R := R)) (erc20_block_1365_taken_memory (msg := msg) (mem := mem)) rdata st C' := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1365) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.caller d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 21 rfl
  have r8 := r7.and d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 21 rfl
  have r10 := r9.and d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (32 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.add d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.dup2 d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.mstoreW d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (32 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.add d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.push0 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.keccakHolds d20.head hk1427 hks1427 rfl
  have d21 := d20.next 1 rfl
  obtain ⟨C1, hC1, r22⟩ := r21.sload d21.head (by rd_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.lt d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.iszero d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.push2 (1493 : U256) d24.head d24.data (by rd_ov)
  have d25 := d24.next 3 rfl
  have r26 := r25.jumpiT d25.head hcond (Examples.ERC20.Bytecode.jumpdest_code (t := 1493) rfl rfl)
  exact ⟨_, by omega, r26⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1365_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {kb1427 : ByteArray}
    (hstack : R.length + 7 ≤ 1024)
    (hk1427 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (0 : U256)) 0 kb1427)
    (hks1427 : kb1427.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (hcond : (isZero (lessThan (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb1427))) x0)) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 1365 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1493 (erc20_block_1365_taken_stack (x0 := x0) (R := R)) (erc20_block_1365_taken_memory (msg := msg) (mem := mem)) rdata st C' := by
  obtain ⟨C, -, h⟩ := erc20_block_1365_taken hF hstack hk1427 hks1427 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `erc20_block_1365_fallthrough`. -/
abbrev erc20_block_1365_fallthrough_stack {x0 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: x0 :: R)

/-- Final memory for bytecode block summary `erc20_block_1365_fallthrough`. -/
abbrev erc20_block_1365_fallthrough_memory {msg : Message fork} {mem : ByteArray} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (0 : U256))

/-- Automatically generated RD summary for bytecode block at pc 1365. -/
theorem erc20_block_1365_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {kb1427 : ByteArray}
    (hstack : R.length + 7 ≤ 1024)
    (hk1427 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (0 : U256)) 0 kb1427)
    (hks1427 : kb1427.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (hcond : (isZero (lessThan (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb1427))) x0)) = 0)
    (h : RD fork erc20Bytecode msg g e0 1365 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork erc20Bytecode msg g e0 1435 (erc20_block_1365_fallthrough_stack (x0 := x0) (R := R)) (erc20_block_1365_fallthrough_memory (msg := msg) (mem := mem)) rdata st C' := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1365) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.caller d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 21 rfl
  have r8 := r7.and d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 21 rfl
  have r10 := r9.and d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (32 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.add d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.dup2 d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.mstoreW d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (32 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.add d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.push0 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.keccakHolds d20.head hk1427 hks1427 rfl
  have d21 := d20.next 1 rfl
  obtain ⟨C1, hC1, r22⟩ := r21.sload d21.head (by rd_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.lt d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.iszero d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.push2 (1493 : U256) d24.head d24.data (by rd_ov)
  have d25 := d24.next 3 rfl
  have r26 := r25.jumpiNT d25.head hcond
  exact ⟨_, by omega, r26⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1365_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {kb1427 : ByteArray}
    (hstack : R.length + 7 ≤ 1024)
    (hk1427 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (0 : U256)) 0 kb1427)
    (hks1427 : kb1427.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (hcond : (isZero (lessThan (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb1427))) x0)) = 0)
    (h : RD fork erc20Bytecode msg g e0 1365 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1435 (erc20_block_1365_fallthrough_stack (x0 := x0) (R := R)) (erc20_block_1365_fallthrough_memory (msg := msg) (mem := mem)) rdata st C' := by
  obtain ⟨C, -, h⟩ := erc20_block_1365_fallthrough hF hstack hk1427 hks1427 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `erc20_block_1435`. -/
abbrev erc20_block_1435_stack {R : List U256} {m1437 : U256} : List U256 :=
  (((4 : U256) + m1437) :: (1484 : U256) :: R)

/-- Final memory for bytecode block summary `erc20_block_1435`. -/
abbrev erc20_block_1435_memory {mem : ByteArray} {m1437 : U256} : ByteArray :=
  (writeWord mem m1437 (0x8c379a000000000000000000000000000000000000000000000000000000000 : U256))

/-- Automatically generated RD summary for bytecode block at pc 1435. -/
theorem erc20_block_1435 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m1437 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm1437 : Holds mem 64 (wordBytes m1437))
    (h : RD fork erc20Bytecode msg g e0 1435 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2477 (erc20_block_1435_stack (R := R) (m1437 := m1437)) (erc20_block_1435_memory (mem := mem) (m1437 := m1437)) rdata st (C + (38 + growCost mem [(m1437, 32)])) := by
  have r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code hF (t := 1365) rfl).drop 26 1435 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mloadHolds d1.head hm1437
  have d2 := d1.next 1 rfl
  have r3 := r2.push32 (0x8c379a000000000000000000000000000000000000000000000000000000000 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 33 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.mstoreW d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (4 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.add d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (1484 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.swap1 d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (2477 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jump d10.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2477) rfl rfl)
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1435_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m1437 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm1437 : Holds mem 64 (wordBytes m1437))
    (h : RD fork erc20Bytecode msg g e0 1435 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2477 (erc20_block_1435_stack (R := R) (m1437 := m1437)) (erc20_block_1435_memory (mem := mem) (m1437 := m1437)) rdata st C' := by
  exact RD.pack (erc20_block_1435 hF hstack hm1437 h)

/-- Automatically generated RD summary for bytecode block at pc 1484. -/
theorem erc20_block_1484 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m1487 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm1487 : Holds mem 64 (wordBytes m1487))
    (h : RD fork erc20Bytecode msg g e0 1484 (x0 :: R) mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1484) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm1487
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

/-- Final stack for bytecode block summary `erc20_block_1493`. -/
abbrev erc20_block_1493_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {x1 : U256} {R : List U256} {kb1554 : ByteArray} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb1554))) :: x1 :: (1568 : U256) :: (0 : U256) :: (keccak kb1554) :: x1 :: x0 :: x1 :: R)

/-- Final memory for bytecode block summary `erc20_block_1493`. -/
abbrev erc20_block_1493_memory {msg : Message fork} {mem : ByteArray} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (0 : U256))

/-- Automatically generated RD summary for bytecode block at pc 1493. -/
theorem erc20_block_1493 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb1554 : ByteArray}
    (hstack : R.length + 9 ≤ 1024)
    (hk1554 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (0 : U256)) 0 kb1554)
    (hks1554 : kb1554.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (h : RD fork erc20Bytecode msg g e0 1493 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork erc20Bytecode msg g e0 2552 (erc20_block_1493_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (R := R) (kb1554 := kb1554)) (erc20_block_1493_memory (msg := msg) (mem := mem)) rdata st C' := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1493) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.caller d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 21 rfl
  have r7 := r6.and d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 21 rfl
  have r9 := r8.and d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.dup2 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.mstoreW d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (32 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.add d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.dup2 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.mstoreW d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (32 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.add d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.push0 d18.head (by rd_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.keccakHolds d19.head hk1554 hks1554 rfl
  have d20 := d19.next 1 rfl
  have r21 := r20.push0 d20.head (by rd_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.dup3 d21.head (by rd_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup3 d22.head (by rd_ov)
  have d23 := d22.next 1 rfl
  obtain ⟨C1, hC1, r24⟩ := r23.sload d23.head (by rd_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push2 (1568 : U256) d24.head d24.data (by rd_ov)
  have d25 := d24.next 3 rfl
  have r26 := r25.swap2 d25.head
  have d26 := d25.next 1 rfl
  have r27 := r26.swap1 d26.head
  have d27 := d26.next 1 rfl
  have r28 := r27.push2 (2552 : U256) d27.head d27.data (by rd_ov)
  have d28 := d27.next 3 rfl
  have r29 := r28.jump d28.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2552) rfl rfl)
  exact ⟨_, by omega, r29⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1493_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb1554 : ByteArray}
    (hstack : R.length + 9 ≤ 1024)
    (hk1554 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (0 : U256)) 0 kb1554)
    (hks1554 : kb1554.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (h : RD fork erc20Bytecode msg g e0 1493 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2552 (erc20_block_1493_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (R := R) (kb1554 := kb1554)) (erc20_block_1493_memory (msg := msg) (mem := mem)) rdata st C' := by
  obtain ⟨C, -, h⟩ := erc20_block_1493 hF hstack hk1554 hks1554 h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `erc20_block_1568`. -/
abbrev erc20_block_1568_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {x2 : U256} {x4 : U256} {x5 : U256} {x6 : U256} {R : List U256} {kb1636 : ByteArray} : List U256 :=
  (((sstoreState st msg.currentTarget (U256.toBeBytes x2) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb1636))) :: x5 :: (1650 : U256) :: (0 : U256) :: (keccak kb1636) :: x5 :: x4 :: x5 :: x6 :: R)

/-- Final memory for bytecode block summary `erc20_block_1568`. -/
abbrev erc20_block_1568_memory {mem : ByteArray} {x6 : U256} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x6))) ((32 : U256) + (0 : U256)) (0 : U256))

/-- Automatically generated RD summary for bytecode block at pc 1568. -/
theorem erc20_block_1568 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256} {kb1636 : ByteArray}
    (hstack : R.length + 10 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hk1636 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x6))) ((32 : U256) + (0 : U256)) (0 : U256)) 0 kb1636)
    (hks1636 : kb1636.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (h : RD fork erc20Bytecode msg g e0 1568 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork erc20Bytecode msg g e0 2603 (erc20_block_1568_stack (msg := msg) (st := st) (x0 := x0) (x2 := x2) (x4 := x4) (x5 := x5) (x6 := x6) (R := R) (kb1636 := kb1636)) (erc20_block_1568_memory (mem := mem) (x6 := x6)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes x2) x0) C' := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1568) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap3 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  obtain ⟨C1, hC1, r7⟩ := r6.sstore d6.head hstatic
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.dup2 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push0 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push0 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup6 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 21 rfl
  have r14 := r13.and d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 21 rfl
  have r16 := r15.and d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.dup2 d16.head (by rd_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.mstoreW d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (32 : U256) d18.head d18.data (by rd_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.add d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.swap1 d20.head
  have d21 := d20.next 1 rfl
  have r22 := r21.dup2 d21.head (by rd_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.mstoreW d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.push1 (32 : U256) d23.head d23.data (by rd_ov)
  have d24 := d23.next 2 rfl
  have r25 := r24.add d24.head
  have d25 := d24.next 1 rfl
  have r26 := r25.push0 d25.head (by rd_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.keccakHolds d26.head hk1636 hks1636 rfl
  have d27 := d26.next 1 rfl
  have r28 := r27.push0 d27.head (by rd_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.dup3 d28.head (by rd_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.dup3 d29.head (by rd_ov)
  have d30 := d29.next 1 rfl
  obtain ⟨C2, hC2, r31⟩ := r30.sload d30.head (by rd_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.push2 (1650 : U256) d31.head d31.data (by rd_ov)
  have d32 := d31.next 3 rfl
  have r33 := r32.swap2 d32.head
  have d33 := d32.next 1 rfl
  have r34 := r33.swap1 d33.head
  have d34 := d33.next 1 rfl
  have r35 := r34.push2 (2603 : U256) d34.head d34.data (by rd_ov)
  have d35 := d34.next 3 rfl
  have r36 := r35.jump d35.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2603) rfl rfl)
  exact ⟨_, by omega, r36⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1568_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256} {kb1636 : ByteArray}
    (hstack : R.length + 10 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hk1636 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x6))) ((32 : U256) + (0 : U256)) (0 : U256)) 0 kb1636)
    (hks1636 : kb1636.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat)
    (h : RD fork erc20Bytecode msg g e0 1568 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2603 (erc20_block_1568_stack (msg := msg) (st := st) (x0 := x0) (x2 := x2) (x4 := x4) (x5 := x5) (x6 := x6) (R := R) (kb1636 := kb1636)) (erc20_block_1568_memory (mem := mem) (x6 := x6)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes x2) x0) C' := by
  obtain ⟨C, -, h⟩ := erc20_block_1568 hF hstack hstatic hk1636 hks1636 h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `erc20_block_1650`. -/
abbrev erc20_block_1650_stack {msg : Message fork} {x4 : U256} {x5 : U256} {x6 : U256} {R : List U256} {m1740 : U256} : List U256 :=
  (m1740 :: x5 :: (1750 : U256) :: (0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef : U256) :: (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256) :: (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x6) :: x4 :: x5 :: x6 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1650. -/
theorem erc20_block_1650 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256} {m1740 : U256}
    (hstack : R.length + 10 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hm1740 : Holds mem 64 (wordBytes m1740))
    (h : RD fork erc20Bytecode msg g e0 1650 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork erc20Bytecode msg g e0 2073 (erc20_block_1650_stack (msg := msg) (x4 := x4) (x5 := x5) (x6 := x6) (R := R) (m1740 := m1740)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x2) x0) C' := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1650) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap3 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  obtain ⟨C1, hC1, r7⟩ := r6.sstore d6.head hstatic
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.dup3 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 21 rfl
  have r11 := r10.and d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.caller d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 21 rfl
  have r14 := r13.and d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.push32 (0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 33 rfl
  have r16 := r15.dup5 d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (64 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.mloadHolds d17.head hm1740
  have d18 := d17.next 1 rfl
  have r19 := r18.push2 (1750 : U256) d18.head d18.data (by rd_ov)
  have d19 := d18.next 3 rfl
  have r20 := r19.swap2 d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.swap1 d20.head
  have d21 := d20.next 1 rfl
  have r22 := r21.push2 (2073 : U256) d21.head d21.data (by rd_ov)
  have d22 := d21.next 3 rfl
  have r23 := r22.jump d22.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2073) rfl rfl)
  exact ⟨_, by omega, r23⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1650_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256} {m1740 : U256}
    (hstack : R.length + 10 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hm1740 : Holds mem 64 (wordBytes m1740))
    (h : RD fork erc20Bytecode msg g e0 1650 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2073 (erc20_block_1650_stack (msg := msg) (x4 := x4) (x5 := x5) (x6 := x6) (R := R) (m1740 := m1740)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x2) x0) C' := by
  obtain ⟨C, -, h⟩ := erc20_block_1650 hF hstack hstatic hm1740 h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `erc20_block_1750`. -/
abbrev erc20_block_1750_stack {R : List U256} : List U256 :=
  ((1 : U256) :: R)

/-- Final memory for bytecode block summary `erc20_block_1750`. -/
abbrev erc20_block_1750_memory {mem : ByteArray} {x0 : U256} {m1753 : U256} : ByteArray :=
  (grow mem [(m1753, (x0 - m1753))])

/-- Automatically generated RD summary for bytecode block at pc 1750. -/
theorem erc20_block_1750 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 : U256} {R : List U256} {m1753 : U256}
    (hstack : R.length + 10 ≤ 1024)
    (hm1753 : Holds mem 64 (wordBytes m1753))
    (hstatic : msg.isStatic = false)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x7.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 1750 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 x7.toNat (erc20_block_1750_stack (R := R)) (erc20_block_1750_memory (mem := mem) (x0 := x0) (m1753 := m1753)) rdata st (C + (45 + logCost 3 (x0 - m1753) + growCost mem [(m1753, (x0 - m1753))])) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1750) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm1753
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap2 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.log3 d7.head hstatic
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (1 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.swap1 d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.pop d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.swap3 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.swap2 d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.pop d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.pop d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.jump d15.head hvalid
  exact RD.normalizeCounters r16 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1750_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 : U256} {R : List U256} {m1753 : U256}
    (hstack : R.length + 10 ≤ 1024)
    (hm1753 : Holds mem 64 (wordBytes m1753))
    (hstatic : msg.isStatic = false)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x7.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 1750 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x7.toNat (erc20_block_1750_stack (R := R)) (erc20_block_1750_memory (mem := mem) (x0 := x0) (m1753 := m1753)) rdata st C' := by
  exact RD.pack (erc20_block_1750 hF hstack hm1753 hstatic hvalid h)

/-- Final stack for bytecode block summary `erc20_block_1768`. -/
abbrev erc20_block_1768_stack {msg : Message fork} {st : TransactionState} {x2 : U256} {R : List U256} {kb1790 : ByteArray} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb1790))) :: x2 :: R)

/-- Final memory for bytecode block summary `erc20_block_1768`. -/
abbrev erc20_block_1768_memory {mem : ByteArray} {x0 : U256} {x1 : U256} {kb1780 : ByteArray} : ByteArray :=
  (writeWord (writeWord (writeWord (writeWord mem (32 : U256) (1 : U256)) (0 : U256) x1) (32 : U256) (keccak kb1780)) (0 : U256) x0)

/-- Automatically generated RD summary for bytecode block at pc 1768. -/
theorem erc20_block_1768 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256} {kb1780 kb1790 : ByteArray}
    (hstack : R.length + 5 ≤ 1024)
    (hk1780 : Holds (writeWord (writeWord mem (32 : U256) (1 : U256)) (0 : U256) x1) 0 kb1780)
    (hks1780 : kb1780.size = 64)
    (hk1790 : Holds (writeWord (writeWord (writeWord (writeWord mem (32 : U256) (1 : U256)) (0 : U256) x1) (32 : U256) (keccak kb1780)) (0 : U256) x0) 0 kb1790)
    (hks1790 : kb1790.size = 64)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x2.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 1768 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork erc20Bytecode msg g e0 x2.toNat (erc20_block_1768_stack (msg := msg) (st := st) (x2 := x2) (R := R) (kb1790 := kb1790)) (erc20_block_1768_memory (mem := mem) (x0 := x0) (x1 := x1) (kb1780 := kb1780)) rdata st C' := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1768) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (32 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.mstoreW d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push0 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (64 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push0 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.keccakHolds d9.head hk1780 hks1780 rfl
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (32 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.dup1 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push0 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.mstoreW d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (64 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.push0 d16.head (by rd_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.keccakHolds d17.head hk1790 hks1790 rfl
  have d18 := d17.next 1 rfl
  have r19 := r18.push0 d18.head (by rd_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.swap2 d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.pop d20.head
  have d21 := d20.next 1 rfl
  have r22 := r21.swap2 d21.head
  have d22 := d21.next 1 rfl
  have r23 := r22.pop d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.pop d23.head
  have d24 := d23.next 1 rfl
  obtain ⟨C1, hC1, r25⟩ := r24.sload d24.head (by rd_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.dup2 d25.head (by rd_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.jump d26.head hvalid
  exact ⟨_, by omega, r27⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1768_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256} {kb1780 kb1790 : ByteArray}
    (hstack : R.length + 5 ≤ 1024)
    (hk1780 : Holds (writeWord (writeWord mem (32 : U256) (1 : U256)) (0 : U256) x1) 0 kb1780)
    (hks1780 : kb1780.size = 64)
    (hk1790 : Holds (writeWord (writeWord (writeWord (writeWord mem (32 : U256) (1 : U256)) (0 : U256) x1) (32 : U256) (keccak kb1780)) (0 : U256) x0) 0 kb1790)
    (hks1790 : kb1790.size = 64)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x2.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 1768 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x2.toNat (erc20_block_1768_stack (msg := msg) (st := st) (x2 := x2) (R := R) (kb1790 := kb1790)) (erc20_block_1768_memory (mem := mem) (x0 := x0) (x1 := x1) (kb1780 := kb1780)) rdata st C' := by
  obtain ⟨C, -, h⟩ := erc20_block_1768 hF hstack hk1780 hks1780 hk1790 hks1790 hvalid h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 1800. -/
theorem erc20_block_1800 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 1800 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1800) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head

/-- Final stack for bytecode block summary `erc20_block_1804`. -/
abbrev erc20_block_1804_stack {x0 : U256} {R : List U256} : List U256 :=
  ((bitwiseAnd x0 (0xffffffffffffffffffffffffffffffffffffffff : U256)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1804. -/
theorem erc20_block_1804 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x1.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 1804 (x0 :: x1 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 x1.toNat (erc20_block_1804_stack (x0 := x0) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1804) rfl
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
theorem erc20_block_1804_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x1.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 1804 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x1.toNat (erc20_block_1804_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_1804 hF hstack hvalid h)

/-- Final stack for bytecode block summary `erc20_block_1835`. -/
abbrev erc20_block_1835_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (1845 : U256) :: (0 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1835. -/
theorem erc20_block_1835 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 1835 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1804 (erc20_block_1835_stack (x0 := x0) (R := R)) mem rdata st (C + (20)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1835) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (1845 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (1804 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jump d5.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1804) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1835_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 1835 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1804 (erc20_block_1835_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_1835 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_1845`. -/
abbrev erc20_block_1845_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1845. -/
theorem erc20_block_1845 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x3.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 1845 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 x3.toNat (erc20_block_1845_stack (x0 := x0) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1845) rfl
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
theorem erc20_block_1845_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x3.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 1845 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x3.toNat (erc20_block_1845_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_1845 hF hvalid h)

/-- Final stack for bytecode block summary `erc20_block_1852`. -/
abbrev erc20_block_1852_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (1861 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1852. -/
theorem erc20_block_1852 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 1852 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1835 (erc20_block_1852_stack (x0 := x0) (R := R)) mem rdata st (C + (18)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1852) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (1861 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (1835 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1835) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1852_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 1852 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1835 (erc20_block_1852_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_1852 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_1861_taken`. -/
abbrev erc20_block_1861_taken_stack {x1 : U256} {R : List U256} : List U256 :=
  (x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1861. -/
theorem erc20_block_1861_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal x1 x0) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 1861 (x0 :: x1 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1871 (erc20_block_1861_taken_stack (x1 := x1) (R := R)) mem rdata st (C + (20)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1861) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (1871 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.ERC20.Bytecode.jumpdest_code (t := 1871) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1861_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal x1 x0) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 1861 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1871 (erc20_block_1861_taken_stack (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_1861_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `erc20_block_1861_fallthrough`. -/
abbrev erc20_block_1861_fallthrough_stack {x1 : U256} {R : List U256} : List U256 :=
  (x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1861. -/
theorem erc20_block_1861_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal x1 x0) = 0)
    (h : RD fork erc20Bytecode msg g e0 1861 (x0 :: x1 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1868 (erc20_block_1861_fallthrough_stack (x1 := x1) (R := R)) mem rdata st (C + (20)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1861) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (1871 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1861_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal x1 x0) = 0)
    (h : RD fork erc20Bytecode msg g e0 1861 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1868 (erc20_block_1861_fallthrough_stack (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_1861_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 1868. -/
theorem erc20_block_1868 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 1868 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code hF (t := 1861) rfl).drop 5 1868 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `erc20_block_1871`. -/
abbrev erc20_block_1871_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1871. -/
theorem erc20_block_1871 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x1.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 1871 (x0 :: x1 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 x1.toNat (erc20_block_1871_stack (R := R)) mem rdata st (C + (11)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1871) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.jump d2.head hvalid
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1871_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x1.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 1871 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x1.toNat (erc20_block_1871_stack (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_1871 hF hvalid h)

/-- Final stack for bytecode block summary `erc20_block_1874`. -/
abbrev erc20_block_1874_stack {msg : Message fork} {x0 : U256} {R : List U256} : List U256 :=
  ((loadWord msg.data x0.toNat 32) :: (1888 : U256) :: (loadWord msg.data x0.toNat 32) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1874. -/
theorem erc20_block_1874 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 1874 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1852 (erc20_block_1874_stack (msg := msg) (x0 := x0) (R := R)) mem rdata st (C + (31)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1874) rfl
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
  have r7 := r6.push2 (1888 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.dup2 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (1852 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jump d9.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1852) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1874_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 1874 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1852 (erc20_block_1874_stack (msg := msg) (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_1874 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_1888`. -/
abbrev erc20_block_1888_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1888. -/
theorem erc20_block_1888 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x3.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 1888 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 x3.toNat (erc20_block_1888_stack (x0 := x0) (R := R)) mem rdata st (C + (19)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1888) rfl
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
theorem erc20_block_1888_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x3.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 1888 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x3.toNat (erc20_block_1888_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_1888 hF hvalid h)

/-- Final stack for bytecode block summary `erc20_block_1894`. -/
abbrev erc20_block_1894_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1894. -/
theorem erc20_block_1894 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x1.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 1894 (x0 :: x1 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 x1.toNat (erc20_block_1894_stack (x0 := x0) (R := R)) mem rdata st (C + (27)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1894) rfl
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
theorem erc20_block_1894_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x1.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 1894 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x1.toNat (erc20_block_1894_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_1894 hF hstack hvalid h)

/-- Final stack for bytecode block summary `erc20_block_1903`. -/
abbrev erc20_block_1903_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (1912 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1903. -/
theorem erc20_block_1903 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 1903 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1894 (erc20_block_1903_stack (x0 := x0) (R := R)) mem rdata st (C + (18)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1903) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (1912 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (1894 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1894) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1903_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 1903 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1894 (erc20_block_1903_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_1903 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_1912_taken`. -/
abbrev erc20_block_1912_taken_stack {x1 : U256} {R : List U256} : List U256 :=
  (x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1912. -/
theorem erc20_block_1912_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal x1 x0) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 1912 (x0 :: x1 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1922 (erc20_block_1912_taken_stack (x1 := x1) (R := R)) mem rdata st (C + (20)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1912) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (1922 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.ERC20.Bytecode.jumpdest_code (t := 1922) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1912_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal x1 x0) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 1912 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1922 (erc20_block_1912_taken_stack (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_1912_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `erc20_block_1912_fallthrough`. -/
abbrev erc20_block_1912_fallthrough_stack {x1 : U256} {R : List U256} : List U256 :=
  (x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1912. -/
theorem erc20_block_1912_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal x1 x0) = 0)
    (h : RD fork erc20Bytecode msg g e0 1912 (x0 :: x1 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1919 (erc20_block_1912_fallthrough_stack (x1 := x1) (R := R)) mem rdata st (C + (20)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1912) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (1922 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1912_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal x1 x0) = 0)
    (h : RD fork erc20Bytecode msg g e0 1912 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1919 (erc20_block_1912_fallthrough_stack (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_1912_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 1919. -/
theorem erc20_block_1919 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 1919 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code hF (t := 1912) rfl).drop 5 1919 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `erc20_block_1922`. -/
abbrev erc20_block_1922_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1922. -/
theorem erc20_block_1922 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x1.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 1922 (x0 :: x1 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 x1.toNat (erc20_block_1922_stack (R := R)) mem rdata st (C + (11)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1922) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.jump d2.head hvalid
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1922_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x1.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 1922 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x1.toNat (erc20_block_1922_stack (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_1922 hF hvalid h)

/-- Final stack for bytecode block summary `erc20_block_1925`. -/
abbrev erc20_block_1925_stack {msg : Message fork} {x0 : U256} {R : List U256} : List U256 :=
  ((loadWord msg.data x0.toNat 32) :: (1939 : U256) :: (loadWord msg.data x0.toNat 32) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1925. -/
theorem erc20_block_1925 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 1925 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1903 (erc20_block_1925_stack (msg := msg) (x0 := x0) (R := R)) mem rdata st (C + (31)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1925) rfl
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
  have r7 := r6.push2 (1939 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.dup2 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (1903 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jump d9.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1903) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1925_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 1925 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1903 (erc20_block_1925_stack (msg := msg) (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_1925 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_1939`. -/
abbrev erc20_block_1939_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1939. -/
theorem erc20_block_1939 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x3.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 1939 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 x3.toNat (erc20_block_1939_stack (x0 := x0) (R := R)) mem rdata st (C + (19)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1939) rfl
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
theorem erc20_block_1939_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x3.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 1939 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x3.toNat (erc20_block_1939_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_1939 hF hvalid h)

/-- Final stack for bytecode block summary `erc20_block_1945_taken`. -/
abbrev erc20_block_1945_taken_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: (0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1945. -/
theorem erc20_block_1945_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (64 : U256))) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 1945 (x0 :: x1 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1967 (erc20_block_1945_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (36)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1945) rfl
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
  have r10 := r9.push2 (1967 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiT d10.head hcond (Examples.ERC20.Bytecode.jumpdest_code (t := 1967) rfl rfl)
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1945_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (64 : U256))) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 1945 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1967 (erc20_block_1945_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_1945_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `erc20_block_1945_fallthrough`. -/
abbrev erc20_block_1945_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: (0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1945. -/
theorem erc20_block_1945_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (64 : U256))) = 0)
    (h : RD fork erc20Bytecode msg g e0 1945 (x0 :: x1 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1959 (erc20_block_1945_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (36)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1945) rfl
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
  have r10 := r9.push2 (1967 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiNT d10.head hcond
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1945_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (64 : U256))) = 0)
    (h : RD fork erc20Bytecode msg g e0 1945 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1959 (erc20_block_1945_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_1945_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `erc20_block_1959`. -/
abbrev erc20_block_1959_stack {R : List U256} : List U256 :=
  ((1966 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1959. -/
theorem erc20_block_1959 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 1959 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1800 (erc20_block_1959_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code hF (t := 1945) rfl).drop 11 1959 rfl
  have r1 := r0.push2 (1966 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (1800 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1800) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1959_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 1959 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1800 (erc20_block_1959_stack (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_1959 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 1966. -/
theorem erc20_block_1966 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 1966 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1967 R mem rdata st (C + (1)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1966) rfl
  have r1 := r0.jumpdest d0.head
  exact RD.normalizeCounters r1 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1966_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 1966 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1967 R mem rdata st C' := by
  exact RD.pack (erc20_block_1966 hF h)

/-- Final stack for bytecode block summary `erc20_block_1967`. -/
abbrev erc20_block_1967_stack {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {R : List U256} : List U256 :=
  ((x2 + (0 : U256)) :: x3 :: (1980 : U256) :: (0 : U256) :: x0 :: x1 :: x2 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1967. -/
theorem erc20_block_1967 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 1967 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1874 (erc20_block_1967_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem rdata st (C + (29)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1967) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (1980 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.dup6 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup3 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup7 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (1874 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jump d8.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1874) rfl rfl)
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1967_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 1967 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1874 (erc20_block_1967_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_1967 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_1980`. -/
abbrev erc20_block_1980_stack {x0 : U256} {x2 : U256} {x4 : U256} {x5 : U256} {R : List U256} : List U256 :=
  ((x4 + (32 : U256)) :: x5 :: (1997 : U256) :: (32 : U256) :: x2 :: x0 :: x4 :: x5 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1980. -/
theorem erc20_block_1980 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 1980 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1925 (erc20_block_1980_stack (x0 := x0) (x2 := x2) (x4 := x4) (x5 := x5) (R := R)) mem rdata st (C + (37)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1980) rfl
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
  have r6 := r5.push2 (1997 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.dup6 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup3 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup7 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (1925 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jump d11.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1925) rfl rfl)
  exact RD.normalizeCounters r12 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_1980_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 1980 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1925 (erc20_block_1980_stack (x0 := x0) (x2 := x2) (x4 := x4) (x5 := x5) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_1980 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_1997`. -/
abbrev erc20_block_1997_stack {x0 : U256} {x3 : U256} {R : List U256} : List U256 :=
  (x0 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1997. -/
theorem erc20_block_1997 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x6.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 1997 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 x6.toNat (erc20_block_1997_stack (x0 := x0) (x3 := x3) (R := R)) mem rdata st (C + (29)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1997) rfl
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
theorem erc20_block_1997_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x6.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 1997 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x6.toNat (erc20_block_1997_stack (x0 := x0) (x3 := x3) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_1997 hF hvalid h)

/-- Final stack for bytecode block summary `erc20_block_2007`. -/
abbrev erc20_block_2007_stack {x0 : U256} {R : List U256} : List U256 :=
  ((isZero (isZero x0)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 2007. -/
theorem erc20_block_2007 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x1.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2007 (x0 :: x1 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 x1.toNat (erc20_block_2007_stack (x0 := x0) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2007) rfl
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
theorem erc20_block_2007_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x1.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2007 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x1.toNat (erc20_block_2007_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2007 hF hstack hvalid h)

/-- Final stack for bytecode block summary `erc20_block_2018`. -/
abbrev erc20_block_2018_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (2027 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2018. -/
theorem erc20_block_2018 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2018 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2007 (erc20_block_2018_stack (x0 := x0) (R := R)) mem rdata st (C + (18)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2018) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (2027 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (2007 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2007) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2018_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2018 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2007 (erc20_block_2018_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2018 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_2027`. -/
abbrev erc20_block_2027_stack {R : List U256} : List U256 :=
  R

/-- Final memory for bytecode block summary `erc20_block_2027`. -/
abbrev erc20_block_2027_memory {mem : ByteArray} {x0 : U256} {x2 : U256} : ByteArray :=
  (writeWord mem x2 x0)

/-- Automatically generated RD summary for bytecode block at pc 2027. -/
theorem erc20_block_2027 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x3.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2027 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 x3.toNat (erc20_block_2027_stack (R := R)) (erc20_block_2027_memory (mem := mem) (x0 := x0) (x2 := x2)) rdata st (C + (19 + growCost mem [(x2, 32)])) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2027) rfl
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
theorem erc20_block_2027_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x3.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2027 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x3.toNat (erc20_block_2027_stack (R := R)) (erc20_block_2027_memory (mem := mem) (x0 := x0) (x2 := x2)) rdata st C' := by
  exact RD.pack (erc20_block_2027 hF hstack hvalid h)

/-- Final stack for bytecode block summary `erc20_block_2033`. -/
abbrev erc20_block_2033_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  (x1 :: (x0 + (0 : U256)) :: (2052 : U256) :: (x0 + (32 : U256)) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2033. -/
theorem erc20_block_2033 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2033 (x0 :: x1 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2018 (erc20_block_2033_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (42)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2033) rfl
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
  have r8 := r7.push2 (2052 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.push0 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup4 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (2018 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jump d13.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2018) rfl rfl)
  exact RD.normalizeCounters r14 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2033_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2033 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2018 (erc20_block_2033_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2033 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_2052`. -/
abbrev erc20_block_2052_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2052. -/
theorem erc20_block_2052 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x3.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2052 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 x3.toNat (erc20_block_2052_stack (x0 := x0) (R := R)) mem rdata st (C + (19)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2052) rfl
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
theorem erc20_block_2052_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x3.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2052 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x3.toNat (erc20_block_2052_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2052 hF hvalid h)

/-- Final stack for bytecode block summary `erc20_block_2058`. -/
abbrev erc20_block_2058_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (2067 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2058. -/
theorem erc20_block_2058 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2058 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1894 (erc20_block_2058_stack (x0 := x0) (R := R)) mem rdata st (C + (18)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2058) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (2067 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (1894 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1894) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2058_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2058 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1894 (erc20_block_2058_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2058 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_2067`. -/
abbrev erc20_block_2067_stack {R : List U256} : List U256 :=
  R

/-- Final memory for bytecode block summary `erc20_block_2067`. -/
abbrev erc20_block_2067_memory {mem : ByteArray} {x0 : U256} {x2 : U256} : ByteArray :=
  (writeWord mem x2 x0)

/-- Automatically generated RD summary for bytecode block at pc 2067. -/
theorem erc20_block_2067 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x3.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2067 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 x3.toNat (erc20_block_2067_stack (R := R)) (erc20_block_2067_memory (mem := mem) (x0 := x0) (x2 := x2)) rdata st (C + (19 + growCost mem [(x2, 32)])) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2067) rfl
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
theorem erc20_block_2067_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x3.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2067 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x3.toNat (erc20_block_2067_stack (R := R)) (erc20_block_2067_memory (mem := mem) (x0 := x0) (x2 := x2)) rdata st C' := by
  exact RD.pack (erc20_block_2067 hF hstack hvalid h)

/-- Final stack for bytecode block summary `erc20_block_2073`. -/
abbrev erc20_block_2073_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  (x1 :: (x0 + (0 : U256)) :: (2092 : U256) :: (x0 + (32 : U256)) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2073. -/
theorem erc20_block_2073 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2073 (x0 :: x1 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2058 (erc20_block_2073_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (42)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2073) rfl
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
  have r8 := r7.push2 (2092 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.push0 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup4 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (2058 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jump d13.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2058) rfl rfl)
  exact RD.normalizeCounters r14 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2073_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2073 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2058 (erc20_block_2073_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2073 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_2092`. -/
abbrev erc20_block_2092_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2092. -/
theorem erc20_block_2092 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x3.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2092 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 x3.toNat (erc20_block_2092_stack (x0 := x0) (R := R)) mem rdata st (C + (19)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2092) rfl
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
theorem erc20_block_2092_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x3.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2092 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x3.toNat (erc20_block_2092_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2092 hF hvalid h)

/-- Final stack for bytecode block summary `erc20_block_2098_taken`. -/
abbrev erc20_block_2098_taken_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: (0 : U256) :: (0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2098. -/
theorem erc20_block_2098_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (96 : U256))) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 2098 (x0 :: x1 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2121 (erc20_block_2098_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (38)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2098) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (96 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.dup5 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup7 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.sub d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.slt d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.iszero d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (2121 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jumpiT d11.head hcond (Examples.ERC20.Bytecode.jumpdest_code (t := 2121) rfl rfl)
  exact RD.normalizeCounters r12 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2098_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (96 : U256))) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 2098 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2121 (erc20_block_2098_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2098_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `erc20_block_2098_fallthrough`. -/
abbrev erc20_block_2098_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: (0 : U256) :: (0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2098. -/
theorem erc20_block_2098_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (96 : U256))) = 0)
    (h : RD fork erc20Bytecode msg g e0 2098 (x0 :: x1 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2113 (erc20_block_2098_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (38)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2098) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (96 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.dup5 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup7 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.sub d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.slt d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.iszero d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (2121 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jumpiNT d11.head hcond
  exact RD.normalizeCounters r12 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2098_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (96 : U256))) = 0)
    (h : RD fork erc20Bytecode msg g e0 2098 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2113 (erc20_block_2098_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2098_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `erc20_block_2113`. -/
abbrev erc20_block_2113_stack {R : List U256} : List U256 :=
  ((2120 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 2113. -/
theorem erc20_block_2113 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2113 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1800 (erc20_block_2113_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code hF (t := 2098) rfl).drop 12 2113 rfl
  have r1 := r0.push2 (2120 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (1800 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1800) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2113_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2113 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1800 (erc20_block_2113_stack (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2113 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 2120. -/
theorem erc20_block_2120 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 2120 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2121 R mem rdata st (C + (1)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2120) rfl
  have r1 := r0.jumpdest d0.head
  exact RD.normalizeCounters r1 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2120_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 2120 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2121 R mem rdata st C' := by
  exact RD.pack (erc20_block_2120 hF h)

/-- Final stack for bytecode block summary `erc20_block_2121`. -/
abbrev erc20_block_2121_stack {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {R : List U256} : List U256 :=
  ((x3 + (0 : U256)) :: x4 :: (2134 : U256) :: (0 : U256) :: x0 :: x1 :: x2 :: x3 :: x4 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2121. -/
theorem erc20_block_2121 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2121 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1874 (erc20_block_2121_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem rdata st (C + (29)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2121) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (2134 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.dup7 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup3 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup8 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (1874 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jump d8.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1874) rfl rfl)
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2121_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2121 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1874 (erc20_block_2121_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2121 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_2134`. -/
abbrev erc20_block_2134_stack {x0 : U256} {x2 : U256} {x3 : U256} {x5 : U256} {x6 : U256} {R : List U256} : List U256 :=
  ((x5 + (32 : U256)) :: x6 :: (2151 : U256) :: (32 : U256) :: x2 :: x3 :: x0 :: x5 :: x6 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2134. -/
theorem erc20_block_2134 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2134 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1874 (erc20_block_2134_stack (x0 := x0) (x2 := x2) (x3 := x3) (x5 := x5) (x6 := x6) (R := R)) mem rdata st (C + (37)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2134) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap4 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (32 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push2 (2151 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.dup7 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup3 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup8 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (1874 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jump d11.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1874) rfl rfl)
  exact RD.normalizeCounters r12 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2134_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2134 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1874 (erc20_block_2134_stack (x0 := x0) (x2 := x2) (x3 := x3) (x5 := x5) (x6 := x6) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2134 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_2151`. -/
abbrev erc20_block_2151_stack {x0 : U256} {x2 : U256} {x4 : U256} {x5 : U256} {x6 : U256} {R : List U256} : List U256 :=
  ((x5 + (64 : U256)) :: x6 :: (2168 : U256) :: (64 : U256) :: x2 :: x0 :: x4 :: x5 :: x6 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2151. -/
theorem erc20_block_2151 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2151 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1925 (erc20_block_2151_stack (x0 := x0) (x2 := x2) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) mem rdata st (C + (37)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2151) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap3 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (64 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push2 (2168 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.dup7 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup3 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup8 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (1925 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jump d11.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1925) rfl rfl)
  exact RD.normalizeCounters r12 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2151_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2151 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1925 (erc20_block_2151_stack (x0 := x0) (x2 := x2) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2151 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_2168`. -/
abbrev erc20_block_2168_stack {x0 : U256} {x3 : U256} {x4 : U256} {R : List U256} : List U256 :=
  (x0 :: x3 :: x4 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2168. -/
theorem erc20_block_2168 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x7.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2168 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 x7.toNat (erc20_block_2168_stack (x0 := x0) (x3 := x3) (x4 := x4) (R := R)) mem rdata st (C + (29)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2168) rfl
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
  have r8 := r7.pop d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.swap3 d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.jump d9.head hvalid
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2168_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x7.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2168 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x7.toNat (erc20_block_2168_stack (x0 := x0) (x3 := x3) (x4 := x4) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2168 hF hvalid h)

/-- Final stack for bytecode block summary `erc20_block_2178_taken`. -/
abbrev erc20_block_2178_taken_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2178. -/
theorem erc20_block_2178_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 2178 (x0 :: x1 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2199 (erc20_block_2178_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (34)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2178) rfl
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
  have r9 := r8.push2 (2199 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiT d9.head hcond (Examples.ERC20.Bytecode.jumpdest_code (t := 2199) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2178_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 2178 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2199 (erc20_block_2178_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2178_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `erc20_block_2178_fallthrough`. -/
abbrev erc20_block_2178_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2178. -/
theorem erc20_block_2178_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) = 0)
    (h : RD fork erc20Bytecode msg g e0 2178 (x0 :: x1 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2191 (erc20_block_2178_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (34)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2178) rfl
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
  have r9 := r8.push2 (2199 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiNT d9.head hcond
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2178_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) = 0)
    (h : RD fork erc20Bytecode msg g e0 2178 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2191 (erc20_block_2178_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2178_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `erc20_block_2191`. -/
abbrev erc20_block_2191_stack {R : List U256} : List U256 :=
  ((2198 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 2191. -/
theorem erc20_block_2191 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2191 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1800 (erc20_block_2191_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code hF (t := 2178) rfl).drop 10 2191 rfl
  have r1 := r0.push2 (2198 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (1800 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1800) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2191_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2191 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1800 (erc20_block_2191_stack (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2191 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 2198. -/
theorem erc20_block_2198 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 2198 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2199 R mem rdata st (C + (1)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2198) rfl
  have r1 := r0.jumpdest d0.head
  exact RD.normalizeCounters r1 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2198_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 2198 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2199 R mem rdata st C' := by
  exact RD.pack (erc20_block_2198 hF h)

/-- Final stack for bytecode block summary `erc20_block_2199`. -/
abbrev erc20_block_2199_stack {x0 : U256} {x1 : U256} {x2 : U256} {R : List U256} : List U256 :=
  ((x1 + (0 : U256)) :: x2 :: (2212 : U256) :: (0 : U256) :: x0 :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2199. -/
theorem erc20_block_2199 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2199 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1874 (erc20_block_2199_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st (C + (29)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2199) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (2212 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.dup5 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup3 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup6 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (1874 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jump d8.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1874) rfl rfl)
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2199_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2199 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1874 (erc20_block_2199_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2199 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_2212`. -/
abbrev erc20_block_2212_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2212. -/
theorem erc20_block_2212 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x5.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2212 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 x5.toNat (erc20_block_2212_stack (x0 := x0) (R := R)) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2212) rfl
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
theorem erc20_block_2212_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x5.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2212 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x5.toNat (erc20_block_2212_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2212 hF hvalid h)

/-- Final stack for bytecode block summary `erc20_block_2221_taken`. -/
abbrev erc20_block_2221_taken_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: (0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2221. -/
theorem erc20_block_2221_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (64 : U256))) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 2221 (x0 :: x1 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2243 (erc20_block_2221_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (36)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2221) rfl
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
  have r10 := r9.push2 (2243 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiT d10.head hcond (Examples.ERC20.Bytecode.jumpdest_code (t := 2243) rfl rfl)
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2221_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (64 : U256))) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 2221 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2243 (erc20_block_2221_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2221_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `erc20_block_2221_fallthrough`. -/
abbrev erc20_block_2221_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: (0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2221. -/
theorem erc20_block_2221_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (64 : U256))) = 0)
    (h : RD fork erc20Bytecode msg g e0 2221 (x0 :: x1 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2235 (erc20_block_2221_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (36)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2221) rfl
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
  have r10 := r9.push2 (2243 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiNT d10.head hcond
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2221_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (64 : U256))) = 0)
    (h : RD fork erc20Bytecode msg g e0 2221 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2235 (erc20_block_2221_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2221_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `erc20_block_2235`. -/
abbrev erc20_block_2235_stack {R : List U256} : List U256 :=
  ((2242 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 2235. -/
theorem erc20_block_2235 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2235 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1800 (erc20_block_2235_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code hF (t := 2221) rfl).drop 11 2235 rfl
  have r1 := r0.push2 (2242 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (1800 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1800) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2235_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2235 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1800 (erc20_block_2235_stack (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2235 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 2242. -/
theorem erc20_block_2242 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 2242 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2243 R mem rdata st (C + (1)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2242) rfl
  have r1 := r0.jumpdest d0.head
  exact RD.normalizeCounters r1 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2242_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 2242 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2243 R mem rdata st C' := by
  exact RD.pack (erc20_block_2242 hF h)

/-- Final stack for bytecode block summary `erc20_block_2243`. -/
abbrev erc20_block_2243_stack {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {R : List U256} : List U256 :=
  ((x2 + (0 : U256)) :: x3 :: (2256 : U256) :: (0 : U256) :: x0 :: x1 :: x2 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2243. -/
theorem erc20_block_2243 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2243 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1874 (erc20_block_2243_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem rdata st (C + (29)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2243) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (2256 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.dup6 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup3 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup7 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (1874 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jump d8.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1874) rfl rfl)
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2243_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2243 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1874 (erc20_block_2243_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2243 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_2256`. -/
abbrev erc20_block_2256_stack {x0 : U256} {x2 : U256} {x4 : U256} {x5 : U256} {R : List U256} : List U256 :=
  ((x4 + (32 : U256)) :: x5 :: (2273 : U256) :: (32 : U256) :: x2 :: x0 :: x4 :: x5 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2256. -/
theorem erc20_block_2256 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2256 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1874 (erc20_block_2256_stack (x0 := x0) (x2 := x2) (x4 := x4) (x5 := x5) (R := R)) mem rdata st (C + (37)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2256) rfl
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
  have r6 := r5.push2 (2273 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.dup6 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup3 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup7 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (1874 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jump d11.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1874) rfl rfl)
  exact RD.normalizeCounters r12 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2256_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2256 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1874 (erc20_block_2256_stack (x0 := x0) (x2 := x2) (x4 := x4) (x5 := x5) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2256 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_2273`. -/
abbrev erc20_block_2273_stack {x0 : U256} {x3 : U256} {R : List U256} : List U256 :=
  (x0 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2273. -/
theorem erc20_block_2273 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x6.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2273 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 x6.toNat (erc20_block_2273_stack (x0 := x0) (x3 := x3) (R := R)) mem rdata st (C + (29)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2273) rfl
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
theorem erc20_block_2273_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x6.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2273 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x6.toNat (erc20_block_2273_stack (x0 := x0) (x3 := x3) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2273 hF hvalid h)

/-- Final stack for bytecode block summary `erc20_block_2283`. -/
abbrev erc20_block_2283_stack {x0 : U256} {R : List U256} : List U256 :=
  ((x0 + (32 : U256)) :: R)

/-- Final memory for bytecode block summary `erc20_block_2283`. -/
abbrev erc20_block_2283_memory {mem : ByteArray} {x0 : U256} {x1 : U256} : ByteArray :=
  (writeWord mem x0 x1)

/-- Automatically generated RD summary for bytecode block at pc 2283. -/
theorem erc20_block_2283 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x2.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2283 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 x2.toNat (erc20_block_2283_stack (x0 := x0) (R := R)) (erc20_block_2283_memory (mem := mem) (x0 := x0) (x1 := x1)) rdata st (C + (44 + growCost mem [(x0, 32)])) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2283) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.mstoreW d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (32 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup3 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.pop d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.swap3 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.swap2 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.pop d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.pop d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.jump d14.head hvalid
  exact RD.normalizeCounters r15 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2283_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x2.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2283 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x2.toNat (erc20_block_2283_stack (x0 := x0) (R := R)) (erc20_block_2283_memory (mem := mem) (x0 := x0) (x1 := x1)) rdata st C' := by
  exact RD.pack (erc20_block_2283 hF hstack hvalid h)

/-- Final stack for bytecode block summary `erc20_block_2299`. -/
abbrev erc20_block_2299_stack {R : List U256} : List U256 :=
  R

/-- Final memory for bytecode block summary `erc20_block_2299`. -/
abbrev erc20_block_2299_memory {mem : ByteArray} {x0 : U256} : ByteArray :=
  (writeWord mem (x0 + (0 : U256)) (0x45524332303a20696e73756666696369656e7420616c6c6f77616e6365000000 : U256))

/-- Automatically generated RD summary for bytecode block at pc 2299. -/
theorem erc20_block_2299 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x1.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2299 (x0 :: x1 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 x1.toNat (erc20_block_2299_stack (R := R)) (erc20_block_2299_memory (mem := mem) (x0 := x0)) rdata st (C + (25 + growCost mem [((x0 + (0 : U256)), 32)])) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2299) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push32 (0x45524332303a20696e73756666696369656e7420616c6c6f77616e6365000000 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 33 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.mstoreW d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.jump d7.head hvalid
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2299_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x1.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2299 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x1.toNat (erc20_block_2299_stack (R := R)) (erc20_block_2299_memory (mem := mem) (x0 := x0)) rdata st C' := by
  exact RD.pack (erc20_block_2299 hF hstack hvalid h)

/-- Final stack for bytecode block summary `erc20_block_2339`. -/
abbrev erc20_block_2339_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (29 : U256) :: (2351 : U256) :: (0 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2339. -/
theorem erc20_block_2339 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2339 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2283 (erc20_block_2339_stack (x0 := x0) (R := R)) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2339) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (2351 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.push1 (29 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.dup4 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (2283 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2283) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2339_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2339 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2283 (erc20_block_2339_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2339 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_2351`. -/
abbrev erc20_block_2351_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  (x0 :: (2362 : U256) :: x1 :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2351. -/
theorem erc20_block_2351 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2351 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2299 (erc20_block_2351_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2351) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap2 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (2362 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.dup3 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (2299 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2299) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2351_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2351 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2299 (erc20_block_2351_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2351 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_2362`. -/
abbrev erc20_block_2362_stack {x1 : U256} {R : List U256} : List U256 :=
  ((x1 + (32 : U256)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 2362. -/
theorem erc20_block_2362 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x2.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2362 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 x2.toNat (erc20_block_2362_stack (x1 := x1) (R := R)) mem rdata st (C + (31)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2362) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (32 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup3 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head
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
theorem erc20_block_2362_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x2.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2362 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x2.toNat (erc20_block_2362_stack (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2362 hF hstack hvalid h)

/-- Final stack for bytecode block summary `erc20_block_2373`. -/
abbrev erc20_block_2373_stack {x0 : U256} {R : List U256} : List U256 :=
  ((x0 + (32 : U256)) :: (2396 : U256) :: (x0 + (32 : U256)) :: x0 :: R)

/-- Final memory for bytecode block summary `erc20_block_2373`. -/
abbrev erc20_block_2373_memory {mem : ByteArray} {x0 : U256} : ByteArray :=
  (writeWord mem (x0 + (0 : U256)) ((x0 + (32 : U256)) - x0))

/-- Automatically generated RD summary for bytecode block at pc 2373. -/
theorem erc20_block_2373 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2373 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2339 (erc20_block_2373_stack (x0 := x0) (R := R)) (erc20_block_2373_memory (mem := mem) (x0 := x0)) rdata st (C + (54 + growCost mem [((x0 + (0 : U256)), 32)])) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2373) rfl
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
  have r8 := r7.dup2 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup2 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.sub d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push0 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup4 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.add d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.mstoreW d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (2396 : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.dup2 d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push2 (2339 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 3 rfl
  have r18 := r17.jump d17.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2339) rfl rfl)
  exact RD.normalizeCounters r18 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2373_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2373 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2339 (erc20_block_2373_stack (x0 := x0) (R := R)) (erc20_block_2373_memory (mem := mem) (x0 := x0)) rdata st C' := by
  exact RD.pack (erc20_block_2373 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_2396`. -/
abbrev erc20_block_2396_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2396. -/
theorem erc20_block_2396 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x3.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2396 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 x3.toNat (erc20_block_2396_stack (x0 := x0) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2396) rfl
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
theorem erc20_block_2396_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x3.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2396 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x3.toNat (erc20_block_2396_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2396 hF hvalid h)

/-- Final stack for bytecode block summary `erc20_block_2403`. -/
abbrev erc20_block_2403_stack {R : List U256} : List U256 :=
  R

/-- Final memory for bytecode block summary `erc20_block_2403`. -/
abbrev erc20_block_2403_memory {mem : ByteArray} {x0 : U256} : ByteArray :=
  (writeWord mem (x0 + (0 : U256)) (0x45524332303a20696e73756666696369656e742062616c616e63650000000000 : U256))

/-- Automatically generated RD summary for bytecode block at pc 2403. -/
theorem erc20_block_2403 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x1.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2403 (x0 :: x1 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 x1.toNat (erc20_block_2403_stack (R := R)) (erc20_block_2403_memory (mem := mem) (x0 := x0)) rdata st (C + (25 + growCost mem [((x0 + (0 : U256)), 32)])) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2403) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push32 (0x45524332303a20696e73756666696369656e742062616c616e63650000000000 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 33 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.mstoreW d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.jump d7.head hvalid
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2403_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x1.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2403 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x1.toNat (erc20_block_2403_stack (R := R)) (erc20_block_2403_memory (mem := mem) (x0 := x0)) rdata st C' := by
  exact RD.pack (erc20_block_2403 hF hstack hvalid h)

/-- Final stack for bytecode block summary `erc20_block_2443`. -/
abbrev erc20_block_2443_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (27 : U256) :: (2455 : U256) :: (0 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2443. -/
theorem erc20_block_2443 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2443 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2283 (erc20_block_2443_stack (x0 := x0) (R := R)) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2443) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (2455 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.push1 (27 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.dup4 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (2283 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2283) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2443_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2443 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2283 (erc20_block_2443_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2443 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_2455`. -/
abbrev erc20_block_2455_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  (x0 :: (2466 : U256) :: x1 :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2455. -/
theorem erc20_block_2455 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2455 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2403 (erc20_block_2455_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2455) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap2 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (2466 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.dup3 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (2403 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2403) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2455_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2455 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2403 (erc20_block_2455_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2455 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_2466`. -/
abbrev erc20_block_2466_stack {x1 : U256} {R : List U256} : List U256 :=
  ((x1 + (32 : U256)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 2466. -/
theorem erc20_block_2466 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x2.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2466 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 x2.toNat (erc20_block_2466_stack (x1 := x1) (R := R)) mem rdata st (C + (31)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2466) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (32 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup3 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head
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
theorem erc20_block_2466_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x2.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2466 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x2.toNat (erc20_block_2466_stack (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2466 hF hstack hvalid h)

/-- Final stack for bytecode block summary `erc20_block_2477`. -/
abbrev erc20_block_2477_stack {x0 : U256} {R : List U256} : List U256 :=
  ((x0 + (32 : U256)) :: (2500 : U256) :: (x0 + (32 : U256)) :: x0 :: R)

/-- Final memory for bytecode block summary `erc20_block_2477`. -/
abbrev erc20_block_2477_memory {mem : ByteArray} {x0 : U256} : ByteArray :=
  (writeWord mem (x0 + (0 : U256)) ((x0 + (32 : U256)) - x0))

/-- Automatically generated RD summary for bytecode block at pc 2477. -/
theorem erc20_block_2477 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2477 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2443 (erc20_block_2477_stack (x0 := x0) (R := R)) (erc20_block_2477_memory (mem := mem) (x0 := x0)) rdata st (C + (54 + growCost mem [((x0 + (0 : U256)), 32)])) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2477) rfl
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
  have r8 := r7.dup2 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup2 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.sub d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push0 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup4 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.add d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.mstoreW d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (2500 : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.dup2 d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push2 (2443 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 3 rfl
  have r18 := r17.jump d17.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2443) rfl rfl)
  exact RD.normalizeCounters r18 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2477_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2477 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2443 (erc20_block_2477_stack (x0 := x0) (R := R)) (erc20_block_2477_memory (mem := mem) (x0 := x0)) rdata st C' := by
  exact RD.pack (erc20_block_2477 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_2500`. -/
abbrev erc20_block_2500_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2500. -/
theorem erc20_block_2500 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x3.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2500 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 x3.toNat (erc20_block_2500_stack (x0 := x0) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2500) rfl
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
theorem erc20_block_2500_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x3.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2500 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x3.toNat (erc20_block_2500_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2500 hF hvalid h)

/-- Automatically generated RD summary for bytecode block at pc 2507. -/
theorem erc20_block_2507 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2507 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2507) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push32 (0x4e487b7100000000000000000000000000000000000000000000000000000000 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 33 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.mstoreW d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (17 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (4 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (36 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push0 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  exact RD.genRev r9 d9.head

/-- Final stack for bytecode block summary `erc20_block_2552`. -/
abbrev erc20_block_2552_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (2562 : U256) :: (0 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2552. -/
theorem erc20_block_2552 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2552 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1894 (erc20_block_2552_stack (x0 := x0) (R := R)) mem rdata st (C + (20)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2552) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (2562 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (1894 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jump d5.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1894) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2552_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2552 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1894 (erc20_block_2552_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2552 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_2562`. -/
abbrev erc20_block_2562_stack {x0 : U256} {x1 : U256} {x3 : U256} {R : List U256} : List U256 :=
  (x3 :: (2573 : U256) :: x1 :: x0 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2562. -/
theorem erc20_block_2562 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2562 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1894 (erc20_block_2562_stack (x0 := x0) (x1 := x1) (x3 := x3) (R := R)) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2562) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap2 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (2573 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.dup4 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (1894 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1894) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2562_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2562 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1894 (erc20_block_2562_stack (x0 := x0) (x1 := x1) (x3 := x3) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2562 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_2573_taken`. -/
abbrev erc20_block_2573_taken_stack {x0 : U256} {x2 : U256} {R : List U256} : List U256 :=
  ((x2 - x0) :: x2 :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2573. -/
theorem erc20_block_2573_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan (x2 - x0) x2)) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 2573 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2597 (erc20_block_2573_taken_stack (x0 := x0) (x2 := x2) (R := R)) mem rdata st (C + (45)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2573) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap3 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup3 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.dup2 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup2 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.gt d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.iszero d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (2597 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jumpiT d13.head hcond (Examples.ERC20.Bytecode.jumpdest_code (t := 2597) rfl rfl)
  exact RD.normalizeCounters r14 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2573_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan (x2 - x0) x2)) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 2573 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2597 (erc20_block_2573_taken_stack (x0 := x0) (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2573_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `erc20_block_2573_fallthrough`. -/
abbrev erc20_block_2573_fallthrough_stack {x0 : U256} {x2 : U256} {R : List U256} : List U256 :=
  ((x2 - x0) :: x2 :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2573. -/
theorem erc20_block_2573_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan (x2 - x0) x2)) = 0)
    (h : RD fork erc20Bytecode msg g e0 2573 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2589 (erc20_block_2573_fallthrough_stack (x0 := x0) (x2 := x2) (R := R)) mem rdata st (C + (45)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2573) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap3 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup3 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.dup2 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup2 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.gt d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.iszero d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (2597 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jumpiNT d13.head hcond
  exact RD.normalizeCounters r14 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2573_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan (x2 - x0) x2)) = 0)
    (h : RD fork erc20Bytecode msg g e0 2573 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2589 (erc20_block_2573_fallthrough_stack (x0 := x0) (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2573_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `erc20_block_2589`. -/
abbrev erc20_block_2589_stack {R : List U256} : List U256 :=
  ((2596 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 2589. -/
theorem erc20_block_2589 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2589 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2507 (erc20_block_2589_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code hF (t := 2573) rfl).drop 14 2589 rfl
  have r1 := r0.push2 (2596 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (2507 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2507) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2589_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2589 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2507 (erc20_block_2589_stack (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2589 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 2596. -/
theorem erc20_block_2596 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 2596 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2597 R mem rdata st (C + (1)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2596) rfl
  have r1 := r0.jumpdest d0.head
  exact RD.normalizeCounters r1 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2596_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 2596 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2597 R mem rdata st C' := by
  exact RD.pack (erc20_block_2596 hF h)

/-- Final stack for bytecode block summary `erc20_block_2597`. -/
abbrev erc20_block_2597_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2597. -/
theorem erc20_block_2597 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x3.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2597 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 x3.toNat (erc20_block_2597_stack (x0 := x0) (R := R)) mem rdata st (C + (19)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2597) rfl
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
theorem erc20_block_2597_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x3.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2597 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x3.toNat (erc20_block_2597_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2597 hF hvalid h)

/-- Final stack for bytecode block summary `erc20_block_2603`. -/
abbrev erc20_block_2603_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (2613 : U256) :: (0 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2603. -/
theorem erc20_block_2603 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2603 (x0 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1894 (erc20_block_2603_stack (x0 := x0) (R := R)) mem rdata st (C + (20)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2603) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (2613 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (1894 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jump d5.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1894) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2603_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2603 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1894 (erc20_block_2603_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2603 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_2613`. -/
abbrev erc20_block_2613_stack {x0 : U256} {x1 : U256} {x3 : U256} {R : List U256} : List U256 :=
  (x3 :: (2624 : U256) :: x1 :: x0 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2613. -/
theorem erc20_block_2613 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2613 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 1894 (erc20_block_2613_stack (x0 := x0) (x1 := x1) (x3 := x3) (R := R)) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2613) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap2 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (2624 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.dup4 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (1894 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1894) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2613_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2613 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 1894 (erc20_block_2613_stack (x0 := x0) (x1 := x1) (x3 := x3) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2613 hF hstack h)

/-- Final stack for bytecode block summary `erc20_block_2624_taken`. -/
abbrev erc20_block_2624_taken_stack {x0 : U256} {x2 : U256} {R : List U256} : List U256 :=
  ((x2 + x0) :: x2 :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2624. -/
theorem erc20_block_2624_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan x2 (x2 + x0))) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 2624 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2648 (erc20_block_2624_taken_stack (x0 := x0) (x2 := x2) (R := R)) mem rdata st (C + (45)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2624) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap3 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup3 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.dup1 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup3 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.gt d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.iszero d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (2648 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jumpiT d13.head hcond (Examples.ERC20.Bytecode.jumpdest_code (t := 2648) rfl rfl)
  exact RD.normalizeCounters r14 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2624_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan x2 (x2 + x0))) ≠ 0)
    (h : RD fork erc20Bytecode msg g e0 2624 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2648 (erc20_block_2624_taken_stack (x0 := x0) (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2624_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `erc20_block_2624_fallthrough`. -/
abbrev erc20_block_2624_fallthrough_stack {x0 : U256} {x2 : U256} {R : List U256} : List U256 :=
  ((x2 + x0) :: x2 :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2624. -/
theorem erc20_block_2624_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan x2 (x2 + x0))) = 0)
    (h : RD fork erc20Bytecode msg g e0 2624 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2640 (erc20_block_2624_fallthrough_stack (x0 := x0) (x2 := x2) (R := R)) mem rdata st (C + (45)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2624) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap3 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup3 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.dup1 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup3 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.gt d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.iszero d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (2648 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jumpiNT d13.head hcond
  exact RD.normalizeCounters r14 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2624_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan x2 (x2 + x0))) = 0)
    (h : RD fork erc20Bytecode msg g e0 2624 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2640 (erc20_block_2624_fallthrough_stack (x0 := x0) (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2624_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `erc20_block_2640`. -/
abbrev erc20_block_2640_stack {R : List U256} : List U256 :=
  ((2647 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 2640. -/
theorem erc20_block_2640 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2640 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2507 (erc20_block_2640_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code hF (t := 2624) rfl).drop 14 2640 rfl
  have r1 := r0.push2 (2647 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (2507 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2507) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2640_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork erc20Bytecode msg g e0 2640 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2507 (erc20_block_2640_stack (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2640 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 2647. -/
theorem erc20_block_2647 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 2647 R mem rdata st C)
    : RD fork erc20Bytecode msg g e0 2648 R mem rdata st (C + (1)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2647) rfl
  have r1 := r0.jumpdest d0.head
  exact RD.normalizeCounters r1 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem erc20_block_2647_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 2647 R mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 2648 R mem rdata st C' := by
  exact RD.pack (erc20_block_2647 hF h)

/-- Final stack for bytecode block summary `erc20_block_2648`. -/
abbrev erc20_block_2648_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 2648. -/
theorem erc20_block_2648 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x3.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2648 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork erc20Bytecode msg g e0 x3.toNat (erc20_block_2648_stack (x0 := x0) (R := R)) mem rdata st (C + (19)) := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 2648) rfl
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
theorem erc20_block_2648_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations erc20Bytecode) x3.toNat = true)
    (h : RD fork erc20Bytecode msg g e0 2648 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork erc20Bytecode msg g e0 x3.toNat (erc20_block_2648_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (erc20_block_2648 hF hvalid h)

/-- Automatically generated RD summary for bytecode block at pc 2654. -/
theorem erc20_block_2654 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 2654 R mem rdata st C)
    : RDinvalid fork msg e0 := by
  have r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code hF (t := 2648) rfl).drop 6 2654 rfl
  exact RD.invalid r0 d0.data.fst d0.data.snd

end Examples.ERC20.RuntimeBlocks
