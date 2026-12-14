import Reasoning.Reach
import Reasoning.Memory
import Reasoning.JumpDest
import Examples.TinyImmutable.ImmutableCode
import Examples.TinyImmutable.Bytecode

namespace Examples.TinyImmutable.RuntimeBlocks

open EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `tinyImmutable_block_0_taken`. -/
abbrev tinyImmutable_block_0_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Final memory for bytecode block summary `tinyImmutable_block_0_taken`. -/
abbrev tinyImmutable_block_0_taken_memory {mem : ByteArray} : ByteArray :=
  (writeWord mem (64 : U256) (128 : U256))

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem tinyImmutable_block_0_taken (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 0 R mem rdata st C)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 15 (tinyImmutable_block_0_taken_stack (msg := msg) (R := R)) (tinyImmutable_block_0_taken_memory (mem := mem)) rdata st (C + (30 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords hF (t := 0) rfl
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
  have r8 := r7.jumpiT d7.head hcond (Examples.TinyImmutable.Bytecode.jumpdest_code immWords (t := 15) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutable_block_0_taken_packed (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 15 (tinyImmutable_block_0_taken_stack (msg := msg) (R := R)) (tinyImmutable_block_0_taken_memory (mem := mem)) rdata st C' := by
  exact RD.pack (tinyImmutable_block_0_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `tinyImmutable_block_0_fallthrough`. -/
abbrev tinyImmutable_block_0_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Final memory for bytecode block summary `tinyImmutable_block_0_fallthrough`. -/
abbrev tinyImmutable_block_0_fallthrough_memory {mem : ByteArray} : ByteArray :=
  (writeWord mem (64 : U256) (128 : U256))

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem tinyImmutable_block_0_fallthrough (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 0 R mem rdata st C)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 12 (tinyImmutable_block_0_fallthrough_stack (msg := msg) (R := R)) (tinyImmutable_block_0_fallthrough_memory (mem := mem)) rdata st (C + (30 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords hF (t := 0) rfl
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
theorem tinyImmutable_block_0_fallthrough_packed (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 12 (tinyImmutable_block_0_fallthrough_stack (msg := msg) (R := R)) (tinyImmutable_block_0_fallthrough_memory (mem := mem)) rdata st C' := by
  exact RD.pack (tinyImmutable_block_0_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 12. -/
theorem tinyImmutable_block_12 (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 12 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.TinyImmutable.Bytecode.decodes_code immWords hF (t := 0) rfl).drop 8 12 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `tinyImmutable_block_15_taken`. -/
abbrev tinyImmutable_block_15_taken_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 15. -/
theorem tinyImmutable_block_15_taken (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) ≠ 0)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 15 (x0 :: R) mem rdata st C)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 63 (tinyImmutable_block_15_taken_stack (R := R)) mem rdata st (C + (24)) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords hF (t := 15) rfl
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
  have r7 := r6.jumpiT d6.head hcond (Examples.TinyImmutable.Bytecode.jumpdest_code immWords (t := 63) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutable_block_15_taken_packed (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) ≠ 0)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 15 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 63 (tinyImmutable_block_15_taken_stack (R := R)) mem rdata st C' := by
  exact RD.pack (tinyImmutable_block_15_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `tinyImmutable_block_15_fallthrough`. -/
abbrev tinyImmutable_block_15_fallthrough_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 15. -/
theorem tinyImmutable_block_15_fallthrough (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) = 0)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 15 (x0 :: R) mem rdata st C)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 25 (tinyImmutable_block_15_fallthrough_stack (R := R)) mem rdata st (C + (24)) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords hF (t := 15) rfl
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
theorem tinyImmutable_block_15_fallthrough_packed (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) = 0)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 15 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 25 (tinyImmutable_block_15_fallthrough_stack (R := R)) mem rdata st C' := by
  exact RD.pack (tinyImmutable_block_15_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `tinyImmutable_block_25_taken`. -/
abbrev tinyImmutable_block_25_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((bitwiseShr (224 : U256) (loadWord msg.data 0 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 25. -/
theorem tinyImmutable_block_25_taken (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2376452955 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) ≠ 0)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 25 R mem rdata st C)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 67 (tinyImmutable_block_25_taken_stack (msg := msg) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := (Examples.TinyImmutable.Bytecode.decodes_code immWords hF (t := 15) rfl).drop 7 25 rfl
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
  have r6 := r5.push4 (2376452955 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 5 rfl
  have r7 := r6.eq d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (67 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (Examples.TinyImmutable.Bytecode.jumpdest_code immWords (t := 67) rfl rfl)
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutable_block_25_taken_packed (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2376452955 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) ≠ 0)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 25 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 67 (tinyImmutable_block_25_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (tinyImmutable_block_25_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `tinyImmutable_block_25_fallthrough`. -/
abbrev tinyImmutable_block_25_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((bitwiseShr (224 : U256) (loadWord msg.data 0 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 25. -/
theorem tinyImmutable_block_25_fallthrough (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2376452955 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) = 0)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 25 R mem rdata st C)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 41 (tinyImmutable_block_25_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := (Examples.TinyImmutable.Bytecode.decodes_code immWords hF (t := 15) rfl).drop 7 25 rfl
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
  have r6 := r5.push4 (2376452955 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 5 rfl
  have r7 := r6.eq d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (67 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutable_block_25_fallthrough_packed (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2376452955 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) = 0)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 25 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 41 (tinyImmutable_block_25_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (tinyImmutable_block_25_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 41. -/
theorem tinyImmutable_block_41_taken (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (3978024812 : U256) x0) ≠ 0)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 41 (x0 :: R) mem rdata st C)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 148 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.TinyImmutable.Bytecode.decodes_code immWords hF (t := 15) rfl).drop 16 41 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (3978024812 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (148 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.TinyImmutable.Bytecode.jumpdest_code immWords (t := 148) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutable_block_41_taken_packed (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (3978024812 : U256) x0) ≠ 0)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 41 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 148 (x0 :: R) mem rdata st C' := by
  exact RD.pack (tinyImmutable_block_41_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 41. -/
theorem tinyImmutable_block_41_fallthrough (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (3978024812 : U256) x0) = 0)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 41 (x0 :: R) mem rdata st C)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 52 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.TinyImmutable.Bytecode.decodes_code immWords hF (t := 15) rfl).drop 16 41 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (3978024812 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (148 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutable_block_41_fallthrough_packed (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (3978024812 : U256) x0) = 0)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 41 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 52 (x0 :: R) mem rdata st C' := by
  exact RD.pack (tinyImmutable_block_41_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 52. -/
theorem tinyImmutable_block_52_taken (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (4112390170 : U256) x0) ≠ 0)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 52 (x0 :: R) mem rdata st C)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 181 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.TinyImmutable.Bytecode.decodes_code immWords hF (t := 15) rfl).drop 21 52 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (4112390170 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (181 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.TinyImmutable.Bytecode.jumpdest_code immWords (t := 181) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutable_block_52_taken_packed (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (4112390170 : U256) x0) ≠ 0)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 52 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 181 (x0 :: R) mem rdata st C' := by
  exact RD.pack (tinyImmutable_block_52_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 52. -/
theorem tinyImmutable_block_52_fallthrough (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (4112390170 : U256) x0) = 0)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 52 (x0 :: R) mem rdata st C)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 63 (x0 :: R) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := (Examples.TinyImmutable.Bytecode.decodes_code immWords hF (t := 15) rfl).drop 21 52 rfl
  have r1 := r0.dup1 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (4112390170 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (181 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutable_block_52_fallthrough_packed (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (4112390170 : U256) x0) = 0)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 52 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 63 (x0 :: R) mem rdata st C' := by
  exact RD.pack (tinyImmutable_block_52_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 63. -/
theorem tinyImmutable_block_63 (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 63 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords hF (t := 63) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head

/-- Final stack for bytecode block summary `tinyImmutable_block_67`. -/
abbrev tinyImmutable_block_67_stack {immWords : String → U256} {R : List U256} : List U256 :=
  ((immWords "owner") :: (106 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 67. -/
theorem tinyImmutable_block_67 (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 67 R mem rdata st C)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 106 (tinyImmutable_block_67_stack (immWords := immWords) (R := R)) mem rdata st (C + (18)) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords hF (t := 67) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (106 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push32 (immWords "owner") d2.head d2.data (by rd_ov)
  have d3 := d2.next 33 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.jump d4.head (Examples.TinyImmutable.Bytecode.jumpdest_code immWords (t := 106) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutable_block_67_packed (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 67 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 106 (tinyImmutable_block_67_stack (immWords := immWords) (R := R)) mem rdata st C' := by
  exact RD.pack (tinyImmutable_block_67 hF hstack h)

/-- Final stack for bytecode block summary `tinyImmutable_block_106`. -/
abbrev tinyImmutable_block_106_stack {R : List U256} {m109 : U256} : List U256 :=
  (((32 : U256) + m109) :: R)

/-- Final memory for bytecode block summary `tinyImmutable_block_106`. -/
abbrev tinyImmutable_block_106_memory {mem : ByteArray} {x0 : U256} {m109 : U256} : ByteArray :=
  (writeWord mem m109 (bitwiseAnd x0 (0xffffffffffffffffffffffffffffffffffffffff : U256)))

/-- Automatically generated RD summary for bytecode block at pc 106. -/
theorem tinyImmutable_block_106 (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m109 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm109 : Holds mem 64 (wordBytes m109))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 106 (x0 :: R) mem rdata st C)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 139 (tinyImmutable_block_106_stack (R := R) (m109 := m109)) (tinyImmutable_block_106_memory (mem := mem) (x0 := x0) (m109 := m109)) rdata st (C + (31 + growCost mem [(m109, 32)])) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords hF (t := 106) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm109
  have d3 := d2.next 1 rfl
  have r4 := r3.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 21 rfl
  have r5 := r4.swap1 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap2 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.and d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.mstoreW d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (32 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.add d10.head
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutable_block_106_packed (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m109 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm109 : Holds mem 64 (wordBytes m109))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 106 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 139 (tinyImmutable_block_106_stack (R := R) (m109 := m109)) (tinyImmutable_block_106_memory (mem := mem) (x0 := x0) (m109 := m109)) rdata st C' := by
  exact RD.pack (tinyImmutable_block_106 hF hstack hm109 h)

/-- Automatically generated RD summary for bytecode block at pc 139. -/
theorem tinyImmutable_block_139 (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m142 : U256} {out : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hm142 : Holds mem 64 (wordBytes m142))
    (hret : Holds mem m142.toNat out)
    (hretsize : out.size = (x0 - m142).toNat)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 139 (x0 :: R) mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords hF (t := 139) rfl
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

/-- Final stack for bytecode block summary `tinyImmutable_block_148`. -/
abbrev tinyImmutable_block_148_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((4 : U256) :: (BitVec.ofNat 256 msg.data.size) :: (162 : U256) :: (167 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 148. -/
theorem tinyImmutable_block_148 (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 148 R mem rdata st C)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 396 (tinyImmutable_block_148_stack (msg := msg) (R := R)) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords hF (t := 148) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (167 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (162 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.calldatasize d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (4 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push2 (396 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Examples.TinyImmutable.Bytecode.jumpdest_code immWords (t := 396) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutable_block_148_packed (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 148 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 396 (tinyImmutable_block_148_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (tinyImmutable_block_148 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 162. -/
theorem tinyImmutable_block_162 (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 162 R mem rdata st C)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 220 R mem rdata st (C + (12)) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords hF (t := 162) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (220 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.TinyImmutable.Bytecode.jumpdest_code immWords (t := 220) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutable_block_162_packed (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 162 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 220 R mem rdata st C' := by
  exact RD.pack (tinyImmutable_block_162 hF hstack h)

/-- Final stack for bytecode block summary `tinyImmutable_block_167`. -/
abbrev tinyImmutable_block_167_stack {R : List U256} {m170 : U256} : List U256 :=
  (((32 : U256) + m170) :: R)

/-- Final memory for bytecode block summary `tinyImmutable_block_167`. -/
abbrev tinyImmutable_block_167_memory {mem : ByteArray} {x0 : U256} {m170 : U256} : ByteArray :=
  (writeWord mem m170 x0)

/-- Automatically generated RD summary for bytecode block at pc 167. -/
theorem tinyImmutable_block_167 (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m170 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm170 : Holds mem 64 (wordBytes m170))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 167 (x0 :: R) mem rdata st C)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 139 (tinyImmutable_block_167_stack (R := R) (m170 := m170)) (tinyImmutable_block_167_memory (mem := mem) (x0 := x0) (m170 := m170)) rdata st (C + (33 + growCost mem [(m170, 32)])) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords hF (t := 167) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm170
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
  have r9 := r8.push2 (139 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jump d9.head (Examples.TinyImmutable.Bytecode.jumpdest_code immWords (t := 139) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutable_block_167_packed (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m170 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm170 : Holds mem 64 (wordBytes m170))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 167 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 139 (tinyImmutable_block_167_stack (R := R) (m170 := m170)) (tinyImmutable_block_167_memory (mem := mem) (x0 := x0) (m170 := m170)) rdata st C' := by
  exact RD.pack (tinyImmutable_block_167 hF hstack hm170 h)

/-- Final stack for bytecode block summary `tinyImmutable_block_181`. -/
abbrev tinyImmutable_block_181_stack {immWords : String → U256} {R : List U256} : List U256 :=
  ((immWords "scale") :: (167 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 181. -/
theorem tinyImmutable_block_181 (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 181 R mem rdata st C)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 167 (tinyImmutable_block_181_stack (immWords := immWords) (R := R)) mem rdata st (C + (18)) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords hF (t := 181) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (167 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push32 (immWords "scale") d2.head d2.data (by rd_ov)
  have d3 := d2.next 33 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.jump d4.head (Examples.TinyImmutable.Bytecode.jumpdest_code immWords (t := 167) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutable_block_181_packed (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 181 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 167 (tinyImmutable_block_181_stack (immWords := immWords) (R := R)) mem rdata st C' := by
  exact RD.pack (tinyImmutable_block_181 hF hstack h)

/-- Final stack for bytecode block summary `tinyImmutable_block_220_taken`. -/
abbrev tinyImmutable_block_220_taken_stack {R : List U256} : List U256 :=
  ((0 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 220. -/
theorem tinyImmutable_block_220_taken (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (equal (bitwiseAnd (immWords "owner") (0xffffffffffffffffffffffffffffffffffffffff : U256)) msg.caller.toU256) ≠ 0)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 220 R mem rdata st C)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 358 (tinyImmutable_block_220_taken_stack (R := R)) mem rdata st (C + (30)) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords hF (t := 220) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.caller d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 21 rfl
  have r5 := r4.push32 (immWords "owner") d4.head d4.data (by rd_ov)
  have d5 := d4.next 33 rfl
  have r6 := r5.and d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.eq d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (358 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (Examples.TinyImmutable.Bytecode.jumpdest_code immWords (t := 358) rfl rfl)
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutable_block_220_taken_packed (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (equal (bitwiseAnd (immWords "owner") (0xffffffffffffffffffffffffffffffffffffffff : U256)) msg.caller.toU256) ≠ 0)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 220 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 358 (tinyImmutable_block_220_taken_stack (R := R)) mem rdata st C' := by
  exact RD.pack (tinyImmutable_block_220_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `tinyImmutable_block_220_fallthrough`. -/
abbrev tinyImmutable_block_220_fallthrough_stack {R : List U256} : List U256 :=
  ((0 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 220. -/
theorem tinyImmutable_block_220_fallthrough (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (equal (bitwiseAnd (immWords "owner") (0xffffffffffffffffffffffffffffffffffffffff : U256)) msg.caller.toU256) = 0)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 220 R mem rdata st C)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 283 (tinyImmutable_block_220_fallthrough_stack (R := R)) mem rdata st (C + (30)) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords hF (t := 220) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.caller d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 21 rfl
  have r5 := r4.push32 (immWords "owner") d4.head d4.data (by rd_ov)
  have d5 := d4.next 33 rfl
  have r6 := r5.and d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.eq d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (358 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutable_block_220_fallthrough_packed (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (equal (bitwiseAnd (immWords "owner") (0xffffffffffffffffffffffffffffffffffffffff : U256)) msg.caller.toU256) = 0)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 220 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 283 (tinyImmutable_block_220_fallthrough_stack (R := R)) mem rdata st C' := by
  exact RD.pack (tinyImmutable_block_220_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 283. -/
theorem tinyImmutable_block_283 (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m285 m352 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm285 : Holds mem 64 (wordBytes m285))
    (hm352 : Holds (writeWord (writeWord (writeWord (writeWord mem m285 (bitwiseShl (229 : U256) (4594637 : U256))) (m285 + (4 : U256)) (32 : U256)) (m285 + (36 : U256)) (5 : U256)) (m285 + (68 : U256)) (0x6f776e6572000000000000000000000000000000000000000000000000000000 : U256)) 64 (wordBytes m352))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 283 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.TinyImmutable.Bytecode.decodes_code immWords hF (t := 220) rfl).drop 9 283 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mloadHolds d1.head hm285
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
  have r13 := r12.push1 (5 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (36 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.dup3 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.add d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.mstoreW d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push32 (0x6f776e6572000000000000000000000000000000000000000000000000000000 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 33 rfl
  have r19 := r18.push1 (68 : U256) d18.head d18.data (by rd_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.dup3 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.add d20.head
  have d21 := d20.next 1 rfl
  have r22 := r21.mstoreW d21.head
  have d22 := d21.next 1 rfl
  have r23 := r22.push1 (100 : U256) d22.head d22.data (by rd_ov)
  have d23 := d22.next 2 rfl
  have r24 := r23.add d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.push1 (64 : U256) d24.head d24.data (by rd_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.mloadHolds d25.head hm352
  have d26 := d25.next 1 rfl
  have r27 := r26.dup1 d26.head (by rd_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.swap2 d27.head
  have d28 := d27.next 1 rfl
  have r29 := r28.sub d28.head
  have d29 := d28.next 1 rfl
  have r30 := r29.swap1 d29.head
  have d30 := d29.next 1 rfl
  exact RD.genRev r30 d30.head

/-- Final stack for bytecode block summary `tinyImmutable_block_358`. -/
abbrev tinyImmutable_block_358_stack {immWords : String → U256} {x1 : U256} {R : List U256} : List U256 :=
  (((immWords "scale") * x1) :: R)

/-- Automatically generated RD summary for bytecode block at pc 358. -/
theorem tinyImmutable_block_358 (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords)) x2.toNat = true)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 358 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 x2.toNat (tinyImmutable_block_358_stack (immWords := immWords) (x1 := x1) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords hF (t := 358) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push32 (immWords "scale") d2.head d2.data (by rd_ov)
  have d3 := d2.next 33 rfl
  have r4 := r3.mul d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.jump d5.head hvalid
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutable_block_358_packed (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords)) x2.toNat = true)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 358 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 x2.toNat (tinyImmutable_block_358_stack (immWords := immWords) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (tinyImmutable_block_358 hF hstack hvalid h)

/-- Final stack for bytecode block summary `tinyImmutable_block_396_taken`. -/
abbrev tinyImmutable_block_396_taken_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 396. -/
theorem tinyImmutable_block_396_taken (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) ≠ 0)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 396 (x0 :: x1 :: R) mem rdata st C)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 412 (tinyImmutable_block_396_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (34)) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords hF (t := 396) rfl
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
  have r9 := r8.push2 (412 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiT d9.head hcond (Examples.TinyImmutable.Bytecode.jumpdest_code immWords (t := 412) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutable_block_396_taken_packed (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) ≠ 0)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 396 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 412 (tinyImmutable_block_396_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (tinyImmutable_block_396_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `tinyImmutable_block_396_fallthrough`. -/
abbrev tinyImmutable_block_396_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 396. -/
theorem tinyImmutable_block_396_fallthrough (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) = 0)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 396 (x0 :: x1 :: R) mem rdata st C)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 409 (tinyImmutable_block_396_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (34)) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords hF (t := 396) rfl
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
  have r9 := r8.push2 (412 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiNT d9.head hcond
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutable_block_396_fallthrough_packed (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) = 0)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 396 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 409 (tinyImmutable_block_396_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (tinyImmutable_block_396_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 409. -/
theorem tinyImmutable_block_409 (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 409 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.TinyImmutable.Bytecode.decodes_code immWords hF (t := 396) rfl).drop 10 409 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `tinyImmutable_block_412`. -/
abbrev tinyImmutable_block_412_stack {msg : Message fork} {x1 : U256} {R : List U256} : List U256 :=
  ((loadWord msg.data x1.toNat 32) :: R)

/-- Automatically generated RD summary for bytecode block at pc 412. -/
theorem tinyImmutable_block_412 (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords)) x3.toNat = true)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 412 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 x3.toNat (tinyImmutable_block_412_stack (msg := msg) (x1 := x1) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords hF (t := 412) rfl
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
theorem tinyImmutable_block_412_packed (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords)) x3.toNat = true)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 412 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 x3.toNat (tinyImmutable_block_412_stack (msg := msg) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (tinyImmutable_block_412 hF hvalid h)

/-- Automatically generated RD summary for bytecode block at pc 419. -/
theorem tinyImmutable_block_419 (hF : Fork.dencun ≤ fork) {immWords : String → U256} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) msg g e0 419 R mem rdata st C)
    : RDinvalid fork msg e0 := by
  have r0 := h
  have d0 := (Examples.TinyImmutable.Bytecode.decodes_code immWords hF (t := 412) rfl).drop 7 419 rfl
  exact RD.invalid r0 d0.data.fst d0.data.snd

end Examples.TinyImmutable.RuntimeBlocks
