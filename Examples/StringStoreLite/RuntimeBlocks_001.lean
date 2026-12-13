import Reasoning.Reach
import Reasoning.Memory
import Reasoning.JumpDest
import Examples.StringStoreLite.Bytecode

namespace Examples.StringStoreLite.RuntimeBlocks

open EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `ssl_block_0_taken`. -/
abbrev ssl_block_0_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Final memory for bytecode block summary `ssl_block_0_taken`. -/
abbrev ssl_block_0_taken_memory {mem : ByteArray} : ByteArray :=
  (writeWord mem (64 : U256) (128 : U256))

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem ssl_block_0_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 0 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 15 (ssl_block_0_taken_stack (msg := msg) (R := R)) (ssl_block_0_taken_memory (mem := mem)) rdata st (C + (30 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 0) rfl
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
  have r8 := r7.jumpiT d7.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 15) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_0_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 15 (ssl_block_0_taken_stack (msg := msg) (R := R)) (ssl_block_0_taken_memory (mem := mem)) rdata st C' := by
  exact RD.pack (ssl_block_0_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_0_fallthrough`. -/
abbrev ssl_block_0_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Final memory for bytecode block summary `ssl_block_0_fallthrough`. -/
abbrev ssl_block_0_fallthrough_memory {mem : ByteArray} : ByteArray :=
  (writeWord mem (64 : U256) (128 : U256))

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem ssl_block_0_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 0 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 12 (ssl_block_0_fallthrough_stack (msg := msg) (R := R)) (ssl_block_0_fallthrough_memory (mem := mem)) rdata st (C + (30 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 0) rfl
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
theorem ssl_block_0_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 12 (ssl_block_0_fallthrough_stack (msg := msg) (R := R)) (ssl_block_0_fallthrough_memory (mem := mem)) rdata st C' := by
  exact RD.pack (ssl_block_0_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 12. -/
theorem ssl_block_12 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 12 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 0) rfl).drop 8 12 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `ssl_block_15_taken`. -/
abbrev ssl_block_15_taken_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 15. -/
theorem ssl_block_15_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 15 (x0 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 63 (ssl_block_15_taken_stack (R := R)) mem rdata st (C + (24)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 15) rfl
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
  have r6 := r5.push2 (63 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 63) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_15_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 15 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 63 (ssl_block_15_taken_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_15_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_15_fallthrough`. -/
abbrev ssl_block_15_fallthrough_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 15. -/
theorem ssl_block_15_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 15 (x0 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 25 (ssl_block_15_fallthrough_stack (R := R)) mem rdata st (C + (24)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 15) rfl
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
  have r6 := r5.push2 (63 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_15_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 15 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 25 (ssl_block_15_fallthrough_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_15_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_25_taken`. -/
abbrev ssl_block_25_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((bitwiseShr (224 : U256) (loadWord msg.data 0 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 25. -/
theorem ssl_block_25_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1322485854 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 25 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 67 (ssl_block_25_taken_stack (msg := msg) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 15) rfl).drop 7 25 rfl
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
  have r6 := r5.push4 (1322485854 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 5 rfl
  have r7 := r6.eq d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (67 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 67) rfl rfl)
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_25_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1322485854 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 25 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 67 (ssl_block_25_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_25_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_25_fallthrough`. -/
abbrev ssl_block_25_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((bitwiseShr (224 : U256) (loadWord msg.data 0 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 25. -/
theorem ssl_block_25_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1322485854 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 25 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 41 (ssl_block_25_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 15) rfl).drop 7 25 rfl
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
  have r6 := r5.push4 (1322485854 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 5 rfl
  have r7 := r6.eq d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (67 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_25_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (1322485854 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 25 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 41 (ssl_block_25_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_25_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 41. -/
theorem ssl_block_41_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2748538678 : U256) x0) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 41 (x0 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 115 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 15) rfl).drop 16 41 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (2748538678 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (115 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 115) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_41_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2748538678 : U256) x0) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 41 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 115 (x0 :: R) mem rdata st C' := by
  exact RD.pack (ssl_block_41_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 41. -/
theorem ssl_block_41_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2748538678 : U256) x0) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 41 (x0 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 52 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 15) rfl).drop 16 41 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (2748538678 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (115 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_41_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2748538678 : U256) x0) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 41 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 52 (x0 :: R) mem rdata st C' := by
  exact RD.pack (ssl_block_41_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 52. -/
theorem ssl_block_52_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2799673954 : U256) x0) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 52 (x0 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 145 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 15) rfl).drop 21 52 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (2799673954 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (145 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 145) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_52_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2799673954 : U256) x0) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 52 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 145 (x0 :: R) mem rdata st C' := by
  exact RD.pack (ssl_block_52_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 52. -/
theorem ssl_block_52_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2799673954 : U256) x0) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 52 (x0 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 63 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 15) rfl).drop 21 52 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (2799673954 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (145 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_52_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2799673954 : U256) x0) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 52 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 63 (x0 :: R) mem rdata st C' := by
  exact RD.pack (ssl_block_52_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 63. -/
theorem ssl_block_63 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 63 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 63) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head

/-- Final stack for bytecode block summary `ssl_block_67`. -/
abbrev ssl_block_67_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((4 : U256) :: ((4 : U256) + ((BitVec.ofNat 256 msg.data.size) - (4 : U256))) :: (88 : U256) :: (93 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 67. -/
theorem ssl_block_67 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 67 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 645 (ssl_block_67_stack (msg := msg) (R := R)) mem rdata st (C + (44)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 67) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (93 : U256) d1.head d1.data (by rd_ov)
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
  have r10 := r9.push2 (88 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.swap2 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.swap1 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (645 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jump d13.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 645) rfl rfl)
  exact RD.normalizeCounters r14 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_67_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 67 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 645 (ssl_block_67_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_67 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 88. -/
theorem ssl_block_88 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 88 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 175 R mem rdata st (C + (12)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 88) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (175 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 175) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_88_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 88 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 175 R mem rdata st C' := by
  exact RD.pack (ssl_block_88 hF hstack h)

/-- Final stack for bytecode block summary `ssl_block_93`. -/
abbrev ssl_block_93_stack {x0 : U256} {R : List U256} {m96 : U256} : List U256 :=
  (m96 :: x0 :: (106 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 93. -/
theorem ssl_block_93 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m96 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm96 : Holds mem 64 (wordBytes m96))
    (h : RD fork stringStoreLiteBytecode msg g e0 93 (x0 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 744 (ssl_block_93_stack (x0 := x0) (R := R) (m96 := m96)) mem rdata st (C + (27)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 93) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm96
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (106 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.swap2 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (744 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 744) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_93_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m96 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm96 : Holds mem 64 (wordBytes m96))
    (h : RD fork stringStoreLiteBytecode msg g e0 93 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 744 (ssl_block_93_stack (x0 := x0) (R := R) (m96 := m96)) mem rdata st C' := by
  exact RD.pack (ssl_block_93 hF hstack hm96 h)

/-- Automatically generated RD summary for bytecode block at pc 106. -/
theorem ssl_block_106 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m109 : U256} {out : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hm109 : Holds mem 64 (wordBytes m109))
    (hret : Holds mem m109.toNat out)
    (hretsize : out.size = (x0 - m109).toNat)
    (h : RD fork stringStoreLiteBytecode msg g e0 106 (x0 :: R) mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 106) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm109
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

/-- Final stack for bytecode block summary `ssl_block_115`. -/
abbrev ssl_block_115_stack {R : List U256} : List U256 :=
  ((123 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 115. -/
theorem ssl_block_115 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 115 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 273 (ssl_block_115_stack (R := R)) mem rdata st (C + (15)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 115) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (123 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (273 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jump d3.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 273) rfl rfl)
  exact RD.normalizeCounters r4 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_115_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 115 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 273 (ssl_block_115_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_115 hF hstack h)

/-- Final stack for bytecode block summary `ssl_block_123`. -/
abbrev ssl_block_123_stack {x0 : U256} {R : List U256} {m126 : U256} : List U256 :=
  (m126 :: x0 :: (136 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 123. -/
theorem ssl_block_123 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m126 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm126 : Holds mem 64 (wordBytes m126))
    (h : RD fork stringStoreLiteBytecode msg g e0 123 (x0 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 744 (ssl_block_123_stack (x0 := x0) (R := R) (m126 := m126)) mem rdata st (C + (27)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 123) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm126
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (136 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.swap2 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (744 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 744) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_123_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m126 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm126 : Holds mem 64 (wordBytes m126))
    (h : RD fork stringStoreLiteBytecode msg g e0 123 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 744 (ssl_block_123_stack (x0 := x0) (R := R) (m126 := m126)) mem rdata st C' := by
  exact RD.pack (ssl_block_123 hF hstack hm126 h)

/-- Automatically generated RD summary for bytecode block at pc 136. -/
theorem ssl_block_136 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m139 : U256} {out : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hm139 : Holds mem 64 (wordBytes m139))
    (hret : Holds mem m139.toNat out)
    (hretsize : out.size = (x0 - m139).toNat)
    (h : RD fork stringStoreLiteBytecode msg g e0 136 (x0 :: R) mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 136) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm139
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

/-- Final stack for bytecode block summary `ssl_block_145`. -/
abbrev ssl_block_145_stack {R : List U256} : List U256 :=
  ((153 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 145. -/
theorem ssl_block_145 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 145 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 293 (ssl_block_145_stack (R := R)) mem rdata st (C + (15)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 145) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (153 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (293 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jump d3.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 293) rfl rfl)
  exact RD.normalizeCounters r4 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_145_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 145 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 293 (ssl_block_145_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_145 hF hstack h)

/-- Final stack for bytecode block summary `ssl_block_153`. -/
abbrev ssl_block_153_stack {x0 : U256} {R : List U256} {m156 : U256} : List U256 :=
  (m156 :: x0 :: (166 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 153. -/
theorem ssl_block_153 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m156 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm156 : Holds mem 64 (wordBytes m156))
    (h : RD fork stringStoreLiteBytecode msg g e0 153 (x0 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 744 (ssl_block_153_stack (x0 := x0) (R := R) (m156 := m156)) mem rdata st (C + (27)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 153) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm156
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (166 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.swap2 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (744 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 744) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_153_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m156 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm156 : Holds mem 64 (wordBytes m156))
    (h : RD fork stringStoreLiteBytecode msg g e0 153 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 744 (ssl_block_153_stack (x0 := x0) (R := R) (m156 := m156)) mem rdata st C' := by
  exact RD.pack (ssl_block_153 hF hstack hm156 h)

/-- Automatically generated RD summary for bytecode block at pc 166. -/
theorem ssl_block_166 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m169 : U256} {out : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hm169 : Holds mem 64 (wordBytes m169))
    (hret : Holds mem m169.toNat out)
    (hretsize : out.size = (x0 - m169).toNat)
    (h : RD fork stringStoreLiteBytecode msg g e0 166 (x0 :: R) mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 166) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm169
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

/-- Final stack for bytecode block summary `ssl_block_175`. -/
abbrev ssl_block_175_stack {x0 : U256} {x1 : U256} {R : List U256} {m196 : U256} : List U256 :=
  ((0 : U256) :: m196 :: (0 : U256) :: x0 :: x1 :: R)

/-- Final memory for bytecode block summary `ssl_block_175`. -/
abbrev ssl_block_175_memory {msg : Message fork} {mem : ByteArray} {x0 : U256} {x1 : U256} {m196 : U256} : ByteArray :=
  (writeWord (memoryWrite (grow (writeWord (writeWord mem (64 : U256) (m196 + ((32 : U256) + ((div ((31 : U256) + x0) (32 : U256)) * (32 : U256))))) m196 x0) [(((32 : U256) + m196), x0)]) ((32 : U256) + m196).toNat ⟨(bufferRead msg.data x1.toNat x0.toNat).toArray⟩) (((32 : U256) + m196) + x0) (0 : U256))

/-- Automatically generated RD summary for bytecode block at pc 175. -/
theorem ssl_block_175 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {m196 : U256}
    (hstack : R.length + 14 ≤ 1024)
    (hm196 : Holds mem 64 (wordBytes m196))
    (h : RD fork stringStoreLiteBytecode msg g e0 175 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 247 (ssl_block_175_stack (x0 := x0) (x1 := x1) (R := R) (m196 := m196)) (ssl_block_175_memory (msg := msg) (mem := mem) (x0 := x0) (x1 := x1) (m196 := m196)) rdata st (C + (183 + growCost mem [((64 : U256), 32)] + growCost (writeWord mem (64 : U256) (m196 + ((32 : U256) + ((div ((31 : U256) + x0) (32 : U256)) * (32 : U256))))) [(m196, 32)] + 3 * wordCount x0.toNat + growCost (writeWord (writeWord mem (64 : U256) (m196 + ((32 : U256) + ((div ((31 : U256) + x0) (32 : U256)) * (32 : U256))))) m196 x0) [(((32 : U256) + m196), x0)] + growCost (memoryWrite (grow (writeWord (writeWord mem (64 : U256) (m196 + ((32 : U256) + ((div ((31 : U256) + x0) (32 : U256)) * (32 : U256))))) m196 x0) [(((32 : U256) + m196), x0)]) ((32 : U256) + m196).toNat ⟨(bufferRead msg.data x1.toNat x0.toNat).toArray⟩) [((((32 : U256) + m196) + x0), 32)])) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 175) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup4 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup4 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup1 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (31 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.add d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (32 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.dup1 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap2 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.div d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.mul d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (32 : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.add d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (64 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.mloadHolds d17.head hm196
  have d18 := d17.next 1 rfl
  have r19 := r18.swap1 d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.dup2 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.add d20.head
  have d21 := d20.next 1 rfl
  have r22 := r21.push1 (64 : U256) d21.head d21.data (by rd_ov)
  have d22 := d21.next 2 rfl
  have r23 := r22.mstoreW d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.dup1 d23.head (by rd_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.swap4 d24.head
  have d25 := d24.next 1 rfl
  have r26 := r25.swap3 d25.head
  have d26 := d25.next 1 rfl
  have r27 := r26.swap2 d26.head
  have d27 := d26.next 1 rfl
  have r28 := r27.swap1 d27.head
  have d28 := d27.next 1 rfl
  have r29 := r28.dup2 d28.head (by rd_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.dup2 d29.head (by rd_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.mstoreW d30.head
  have d31 := d30.next 1 rfl
  have r32 := r31.push1 (32 : U256) d31.head d31.data (by rd_ov)
  have d32 := d31.next 2 rfl
  have r33 := r32.add d32.head
  have d33 := d32.next 1 rfl
  have r34 := r33.dup4 d33.head (by rd_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.dup4 d34.head (by rd_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.dup1 d35.head (by rd_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.dup3 d36.head (by rd_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.dup5 d37.head (by rd_ov)
  have d38 := d37.next 1 rfl
  have r39 := RD.genCalldatacopy r38 d38.head
  have d39 := d38.next 1 rfl
  have r40 := r39.push0 d39.head (by rd_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.dup2 d40.head (by rd_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.dup5 d41.head (by rd_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.add d42.head
  have d43 := d42.next 1 rfl
  have r44 := r43.mstoreW d43.head
  have d44 := d43.next 1 rfl
  have r45 := r44.push1 (31 : U256) d44.head d44.data (by rd_ov)
  have d45 := d44.next 2 rfl
  have r46 := r45.not d45.head
  have d46 := d45.next 1 rfl
  have r47 := r46.push1 (31 : U256) d46.head d46.data (by rd_ov)
  have d47 := d46.next 2 rfl
  have r48 := r47.dup3 d47.head (by rd_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.add d48.head
  have d49 := d48.next 1 rfl
  have r50 := r49.and d49.head
  have d50 := d49.next 1 rfl
  have r51 := r50.swap1 d50.head
  have d51 := d50.next 1 rfl
  have r52 := r51.pop d51.head
  have d52 := d51.next 1 rfl
  have r53 := r52.dup1 d52.head (by rd_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.dup4 d53.head (by rd_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.add d54.head
  have d55 := d54.next 1 rfl
  have r56 := r55.swap3 d55.head
  have d56 := d55.next 1 rfl
  have r57 := r56.pop d56.head
  have d57 := d56.next 1 rfl
  have r58 := r57.pop d57.head
  have d58 := d57.next 1 rfl
  have r59 := r58.pop d58.head
  have d59 := d58.next 1 rfl
  have r60 := r59.pop d59.head
  have d60 := d59.next 1 rfl
  have r61 := r60.pop d60.head
  have d61 := d60.next 1 rfl
  have r62 := r61.pop d61.head
  have d62 := d61.next 1 rfl
  have r63 := r62.pop d62.head
  have d63 := d62.next 1 rfl
  have r64 := r63.swap1 d63.head
  exact RD.normalizeCounters r64 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_175_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {m196 : U256}
    (hstack : R.length + 14 ≤ 1024)
    (hm196 : Holds mem 64 (wordBytes m196))
    (h : RD fork stringStoreLiteBytecode msg g e0 175 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 247 (ssl_block_175_stack (x0 := x0) (x1 := x1) (R := R) (m196 := m196)) (ssl_block_175_memory (msg := msg) (mem := mem) (x0 := x0) (x1 := x1) (m196 := m196)) rdata st C' := by
  exact RD.pack (ssl_block_175 hF hstack hm196 h)

/-- Final stack for bytecode block summary `ssl_block_247`. -/
abbrev ssl_block_247_stack {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: x1 :: (261 : U256) :: (0 : U256) :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 247. -/
theorem ssl_block_247 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 247 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1350 (ssl_block_247_stack (x1 := x1) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 175) rfl).drop 64 247 rfl
  have r1 := r0.pop d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (261 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.swap2 d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (1350 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jump d9.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1350) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_247_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 247 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1350 (ssl_block_247_stack (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_247 hF hstack h)

/-- Final stack for bytecode block summary `ssl_block_261`. -/
abbrev ssl_block_261_stack {R : List U256} {m264 : U256} : List U256 :=
  (m264 :: R)

/-- Automatically generated RD summary for bytecode block at pc 261. -/
theorem ssl_block_261 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256} {m264 : U256}
    (hstack : R.length + 6 ≤ 1024)
    (hm264 : Holds mem x1.toNat (wordBytes m264))
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x5.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 261 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 x5.toNat (ssl_block_261_stack (R := R) (m264 := m264)) mem rdata st (C + (34)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 261) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.mloadHolds d3.head hm264
  have d4 := d3.next 1 rfl
  have r5 := r4.swap2 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.swap3 d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.swap2 d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.pop d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.pop d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.jump d11.head hvalid
  exact RD.normalizeCounters r12 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_261_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256} {m264 : U256}
    (hstack : R.length + 6 ≤ 1024)
    (hm264 : Holds mem x1.toNat (wordBytes m264))
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x5.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 261 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 x5.toNat (ssl_block_261_stack (R := R) (m264 := m264)) mem rdata st C' := by
  exact RD.pack (ssl_block_261 hF hstack hm264 hvalid h)

/-- Final stack for bytecode block summary `ssl_block_273`. -/
abbrev ssl_block_273_stack {msg : Message fork} {st : TransactionState} {R : List U256} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (0 : U256))) :: (286 : U256) :: (0 : U256) :: (0 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 273. -/
theorem ssl_block_273 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 273 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork stringStoreLiteBytecode msg g e0 869 (ssl_block_273_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 273) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  obtain ⟨C1, hC1, r5⟩ := r4.sload d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (286 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.swap1 d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (869 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jump d8.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 869) rfl rfl)
  exact ⟨_, by omega, r9⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_273_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 273 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 869 (ssl_block_273_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := ssl_block_273 hF hstack h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ssl_block_286`. -/
abbrev ssl_block_286_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 286. -/
theorem ssl_block_286 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x3.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 286 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 x3.toNat (ssl_block_286_stack (x0 := x0) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 286) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.jump d6.head hvalid
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_286_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x3.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 286 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 x3.toNat (ssl_block_286_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_286 hF hvalid h)

/-- Final stack for bytecode block summary `ssl_block_293`. -/
abbrev ssl_block_293_stack {msg : Message fork} {st : TransactionState} {R : List U256} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (0 : U256))) :: (307 : U256) :: (0 : U256) :: (0 : U256) :: (0 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 293. -/
theorem ssl_block_293 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 293 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork stringStoreLiteBytecode msg g e0 869 (ssl_block_293_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 293) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  obtain ⟨C1, hC1, r6⟩ := r5.sload d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (307 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.swap1 d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (869 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jump d9.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 869) rfl rfl)
  exact ⟨_, by omega, r10⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_293_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 293 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 869 (ssl_block_293_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := ssl_block_293 hF hstack h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ssl_block_307`. -/
abbrev ssl_block_307_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {x1 : U256} {R : List U256} {m323 : U256} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes x1)) :: (351 : U256) :: x1 :: ((32 : U256) + m323) :: x0 :: x1 :: m323 :: R)

/-- Final memory for bytecode block summary `ssl_block_307`. -/
abbrev ssl_block_307_memory {mem : ByteArray} {x0 : U256} {m323 : U256} : ByteArray :=
  (writeWord (writeWord mem (64 : U256) (m323 + ((32 : U256) + ((div ((31 : U256) + x0) (32 : U256)) * (32 : U256))))) m323 x0)

/-- Automatically generated RD summary for bytecode block at pc 307. -/
theorem ssl_block_307 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {m323 : U256}
    (hstack : R.length + 8 ≤ 1024)
    (hm323 : Holds mem 64 (wordBytes m323))
    (h : RD fork stringStoreLiteBytecode msg g e0 307 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork stringStoreLiteBytecode msg g e0 869 (ssl_block_307_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (R := R) (m323 := m323)) (ssl_block_307_memory (mem := mem) (x0 := x0) (m323 := m323)) rdata st C' := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 307) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (31 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.add d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (32 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.dup1 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap2 d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.div d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.mul d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (32 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.add d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (64 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.mloadHolds d12.head hm323
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.dup2 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.add d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (64 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.mstoreW d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.dup1 d18.head (by rd_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.swap3 d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.swap2 d20.head
  have d21 := d20.next 1 rfl
  have r22 := r21.swap1 d21.head
  have d22 := d21.next 1 rfl
  have r23 := r22.dup2 d22.head (by rd_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.dup2 d23.head (by rd_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.mstoreW d24.head
  have d25 := d24.next 1 rfl
  have r26 := r25.push1 (32 : U256) d25.head d25.data (by rd_ov)
  have d26 := d25.next 2 rfl
  have r27 := r26.add d26.head
  have d27 := d26.next 1 rfl
  have r28 := r27.dup3 d27.head (by rd_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.dup1 d28.head (by rd_ov)
  have d29 := d28.next 1 rfl
  obtain ⟨C1, hC1, r30⟩ := r29.sload d29.head (by rd_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.push2 (351 : U256) d30.head d30.data (by rd_ov)
  have d31 := d30.next 3 rfl
  have r32 := r31.swap1 d31.head
  have d32 := d31.next 1 rfl
  have r33 := r32.push2 (869 : U256) d32.head d32.data (by rd_ov)
  have d33 := d32.next 3 rfl
  have r34 := r33.jump d33.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 869) rfl rfl)
  exact ⟨_, by omega, r34⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_307_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {m323 : U256}
    (hstack : R.length + 8 ≤ 1024)
    (hm323 : Holds mem 64 (wordBytes m323))
    (h : RD fork stringStoreLiteBytecode msg g e0 307 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 869 (ssl_block_307_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (R := R) (m323 := m323)) (ssl_block_307_memory (mem := mem) (x0 := x0) (m323 := m323)) rdata st C' := by
  obtain ⟨C, -, h⟩ := ssl_block_307 hF hstack hm323 h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 351. -/
theorem ssl_block_351_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero x0) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 351 (x0 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 426 (x0 :: R) mem rdata st (C + (20)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 351) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (426 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 426) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_351_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero x0) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 351 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 426 (x0 :: R) mem rdata st C' := by
  exact RD.pack (ssl_block_351_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 351. -/
theorem ssl_block_351_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero x0) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 351 (x0 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 358 (x0 :: R) mem rdata st (C + (20)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 351) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (426 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_351_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero x0) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 351 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 358 (x0 :: R) mem rdata st C' := by
  exact RD.pack (ssl_block_351_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 358. -/
theorem ssl_block_358_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (lessThan (31 : U256) x0) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 358 (x0 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 385 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 351) rfl).drop 5 358 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (31 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.lt d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (385 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 385) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_358_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (lessThan (31 : U256) x0) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 358 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 385 (x0 :: R) mem rdata st C' := by
  exact RD.pack (ssl_block_358_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 358. -/
theorem ssl_block_358_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (lessThan (31 : U256) x0) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 358 (x0 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 366 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 351) rfl).drop 5 358 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (31 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.lt d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (385 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_358_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (lessThan (31 : U256) x0) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 358 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 366 (x0 :: R) mem rdata st C' := by
  exact RD.pack (ssl_block_358_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_366`. -/
abbrev ssl_block_366_stack {x0 : U256} {x1 : U256} {x2 : U256} {R : List U256} : List U256 :=
  (x0 :: x1 :: ((32 : U256) + x2) :: R)

/-- Final memory for bytecode block summary `ssl_block_366`. -/
abbrev ssl_block_366_memory {msg : Message fork} {mem : ByteArray} {st : TransactionState} {x1 : U256} {x2 : U256} : ByteArray :=
  (writeWord mem x2 ((div (st.getStorage msg.currentTarget (U256.toBeBytes x1)) (256 : U256)) * (256 : U256)))

/-- Automatically generated RD summary for bytecode block at pc 366. -/
theorem ssl_block_366 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 366 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork stringStoreLiteBytecode msg g e0 426 (ssl_block_366_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (ssl_block_366_memory (msg := msg) (mem := mem) (st := st) (x1 := x1) (x2 := x2)) rdata st C' := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 351) rfl).drop 10 366 rfl
  have r1 := r0.push2 (256 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.dup1 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup4 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨C1, hC1, r4⟩ := r3.sload d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.div d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.mul d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.dup4 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.mstoreW d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.swap2 d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (32 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.add d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.swap2 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (426 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jump d13.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 426) rfl rfl)
  exact ⟨_, by omega, r14⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_366_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 366 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 426 (ssl_block_366_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (ssl_block_366_memory (msg := msg) (mem := mem) (st := st) (x1 := x1) (x2 := x2)) rdata st C' := by
  obtain ⟨C, -, h⟩ := ssl_block_366 hF hstack h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ssl_block_385`. -/
abbrev ssl_block_385_stack {x0 : U256} {x2 : U256} {R : List U256} {kb395 : ByteArray} : List U256 :=
  (x2 :: (keccak kb395) :: (x2 + x0) :: R)

/-- Final memory for bytecode block summary `ssl_block_385`. -/
abbrev ssl_block_385_memory {mem : ByteArray} {x1 : U256} : ByteArray :=
  (writeWord mem (0 : U256) x1)

/-- Automatically generated RD summary for bytecode block at pc 385. -/
theorem ssl_block_385 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256} {kb395 : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hk395 : Holds (writeWord mem (0 : U256) x1) 0 kb395)
    (hks395 : kb395.size = 32)
    (h : RD fork stringStoreLiteBytecode msg g e0 385 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 397 (ssl_block_385_stack (x0 := x0) (x2 := x2) (R := R) (kb395 := kb395)) (ssl_block_385_memory (mem := mem) (x1 := x1)) rdata st (C + (26 + growCost mem [((0 : U256), 32)] + keccak256Cost (32 : U256))) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 385) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.add d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.swap2 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push0 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (32 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push0 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.keccakHolds d9.head hk395 hks395 rfl
  have d10 := d9.next 1 rfl
  have r11 := r10.swap1 d10.head
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_385_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256} {kb395 : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hk395 : Holds (writeWord mem (0 : U256) x1) 0 kb395)
    (hks395 : kb395.size = 32)
    (h : RD fork stringStoreLiteBytecode msg g e0 385 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 397 (ssl_block_385_stack (x0 := x0) (x2 := x2) (R := R) (kb395 := kb395)) (ssl_block_385_memory (mem := mem) (x1 := x1)) rdata st C' := by
  exact RD.pack (ssl_block_385 hF hstack hk395 hks395 h)

/-- Final stack for bytecode block summary `ssl_block_397_taken`. -/
abbrev ssl_block_397_taken_stack {x0 : U256} {x1 : U256} {x2 : U256} {R : List U256} : List U256 :=
  (((32 : U256) + x0) :: ((1 : U256) + x1) :: x2 :: R)

/-- Final memory for bytecode block summary `ssl_block_397_taken`. -/
abbrev ssl_block_397_taken_memory {msg : Message fork} {mem : ByteArray} {st : TransactionState} {x0 : U256} {x1 : U256} : ByteArray :=
  (writeWord mem x0 (st.getStorage msg.currentTarget (U256.toBeBytes x1)))

/-- Automatically generated RD summary for bytecode block at pc 397. -/
theorem ssl_block_397_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (greaterThan x2 ((32 : U256) + x0)) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 397 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork stringStoreLiteBytecode msg g e0 397 (ssl_block_397_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (ssl_block_397_taken_memory (msg := msg) (mem := mem) (st := st) (x0 := x0) (x1 := x1)) rdata st C' := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 397) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.mstoreW d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (1 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.add d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (32 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.add d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.dup1 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup4 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.gt d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (397 : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jumpiT d15.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 397) rfl rfl)
  exact ⟨_, by omega, r16⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_397_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (greaterThan x2 ((32 : U256) + x0)) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 397 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 397 (ssl_block_397_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (ssl_block_397_taken_memory (msg := msg) (mem := mem) (st := st) (x0 := x0) (x1 := x1)) rdata st C' := by
  obtain ⟨C, -, h⟩ := ssl_block_397_taken hF hstack hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ssl_block_397_fallthrough`. -/
abbrev ssl_block_397_fallthrough_stack {x0 : U256} {x1 : U256} {x2 : U256} {R : List U256} : List U256 :=
  (((32 : U256) + x0) :: ((1 : U256) + x1) :: x2 :: R)

/-- Final memory for bytecode block summary `ssl_block_397_fallthrough`. -/
abbrev ssl_block_397_fallthrough_memory {msg : Message fork} {mem : ByteArray} {st : TransactionState} {x0 : U256} {x1 : U256} : ByteArray :=
  (writeWord mem x0 (st.getStorage msg.currentTarget (U256.toBeBytes x1)))

/-- Automatically generated RD summary for bytecode block at pc 397. -/
theorem ssl_block_397_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (greaterThan x2 ((32 : U256) + x0)) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 397 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork stringStoreLiteBytecode msg g e0 417 (ssl_block_397_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (ssl_block_397_fallthrough_memory (msg := msg) (mem := mem) (st := st) (x0 := x0) (x1 := x1)) rdata st C' := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 397) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.mstoreW d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (1 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.add d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (32 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.add d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.dup1 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup4 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.gt d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (397 : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jumpiNT d15.head hcond
  exact ⟨_, by omega, r16⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_397_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (greaterThan x2 ((32 : U256) + x0)) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 397 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 417 (ssl_block_397_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (ssl_block_397_fallthrough_memory (msg := msg) (mem := mem) (st := st) (x0 := x0) (x1 := x1)) rdata st C' := by
  obtain ⟨C, -, h⟩ := ssl_block_397_fallthrough hF hstack hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ssl_block_417`. -/
abbrev ssl_block_417_stack {x0 : U256} {x1 : U256} {x2 : U256} {R : List U256} : List U256 :=
  (x2 :: x1 :: (x2 + (bitwiseAnd (31 : U256) (x0 - x2))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 417. -/
theorem ssl_block_417 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 417 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 426 (ssl_block_417_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st (C + (24)) := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 397) rfl).drop 16 417 rfl
  have r1 := r0.dup3 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.sub d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (31 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.and d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup3 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.swap2 d7.head
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_417_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 417 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 426 (ssl_block_417_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_417 hF hstack h)

/-- Final stack for bytecode block summary `ssl_block_426`. -/
abbrev ssl_block_426_stack {x5 : U256} {R : List U256} {m435 : U256} : List U256 :=
  ((0 : U256) :: (0 : U256) :: (449 : U256) :: x5 :: m435 :: R)

/-- Automatically generated RD summary for bytecode block at pc 426. -/
theorem ssl_block_426 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 : U256} {R : List U256} {m435 : U256}
    (hstack : R.length + 8 ≤ 1024)
    (hm435 : Holds mem x5.toNat (wordBytes m435))
    (h : RD fork stringStoreLiteBytecode msg g e0 426 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 453 (ssl_block_426_stack (x5 := x5) (R := R) (m435 := m435)) mem rdata st (C + (51)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 426) rfl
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
  have r6 := r5.pop d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.dup1 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.mloadHolds d9.head hm435
  have d10 := d9.next 1 rfl
  have r11 := r10.swap2 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.pop d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push0 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push0 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (449 : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.swap2 d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.swap1 d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (453 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.jump d18.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 453) rfl rfl)
  exact RD.normalizeCounters r19 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_426_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 : U256} {R : List U256} {m435 : U256}
    (hstack : R.length + 8 ≤ 1024)
    (hm435 : Holds mem x5.toNat (wordBytes m435))
    (h : RD fork stringStoreLiteBytecode msg g e0 426 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 453 (ssl_block_426_stack (x5 := x5) (R := R) (m435 := m435)) mem rdata st C' := by
  exact RD.pack (ssl_block_426 hF hstack hm435 h)

/-- Final stack for bytecode block summary `ssl_block_449`. -/
abbrev ssl_block_449_stack {x1 : U256} {R : List U256} : List U256 :=
  (x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 449. -/
theorem ssl_block_449 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x2.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 449 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 x2.toNat (ssl_block_449_stack (x1 := x1) (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 449) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.jump d3.head hvalid
  exact RD.normalizeCounters r4 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_449_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x2.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 449 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 x2.toNat (ssl_block_449_stack (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_449 hF hvalid h)

end Examples.StringStoreLite.RuntimeBlocks
