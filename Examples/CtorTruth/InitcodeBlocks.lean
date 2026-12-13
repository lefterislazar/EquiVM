import Reasoning.Reach
import Reasoning.Memory
import Reasoning.JumpDest
import Examples.CtorTruth.Initcode

namespace Examples.CtorTruth.InitcodeBlocks

open EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

set_option maxRecDepth 10000

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem ctorTruthInit_block_0 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {out : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hret : Holds (memoryWrite (grow (writeWord mem (64 : U256) (128 : U256)) [((0 : U256), (123 : U256))]) 0 ⟨(bufferRead ctorTruthInitcode 15 123).toArray⟩) 0 out)
    (hretsize : out.size = 123)
    (h : RD fork ctorTruthInitcode msg g e0 0 R mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have r1 := r0.push1 (128 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r2 := r1.push1 (64 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r3 := r2.mstoreW (op_at hF)
  have r4 := r3.push1 (123 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r5 := r4.dup1 (op_at hF) (by rd_ov)
  have r6 := r5.push1 (15 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r7 := r6.push0 (op_at hF) (by rd_ov)
  have r8 := RD.genCodecopy r7 (op_at hF)
  have r9 := r8.push0 (op_at hF) (by rd_ov)
  exact r9.retHolds (op_at hF) hret hretsize

/-- Automatically generated RD summary for bytecode block at pc 14. -/
theorem ctorTruthInit_block_14 (_hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork ctorTruthInitcode msg g e0 14 R mem rdata st C)
    : RDinvalid fork msg e0 := by
  have r0 := h
  exact RD.invalid r0 (by decide) (by decide +kernel)

/-- Final stack for bytecode block summary `ctorTruthInit_block_15_taken`. -/
abbrev ctorTruthInit_block_15_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Final memory for bytecode block summary `ctorTruthInit_block_15_taken`. -/
abbrev ctorTruthInit_block_15_taken_memory {mem : ByteArray} : ByteArray :=
  (writeWord mem (64 : U256) (128 : U256))

/-- Automatically generated RD summary for bytecode block at pc 15. -/
theorem ctorTruthInit_block_15_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (hvalid : isValidJumpDest (validJumpDestinations ctorTruthInitcode) 14 = true)
    (h : RD fork ctorTruthInitcode msg g e0 15 R mem rdata st C)
    : RD fork ctorTruthInitcode msg g e0 14 (ctorTruthInit_block_15_taken_stack (msg := msg) (R := R)) (ctorTruthInit_block_15_taken_memory (mem := mem)) rdata st (C + (30 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have r1 := r0.push1 (128 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r2 := r1.push1 (64 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r3 := r2.mstoreW (op_at hF)
  have r4 := r3.callvalue (op_at hF) (by rd_ov)
  have r5 := r4.dup1 (op_at hF) (by rd_ov)
  have r6 := r5.iszero (op_at hF)
  have r7 := r6.push1 (14 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r8 := r7.jumpiT (op_at hF) hcond hvalid
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ctorTruthInit_block_15_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (hvalid : isValidJumpDest (validJumpDestinations ctorTruthInitcode) 14 = true)
    (h : RD fork ctorTruthInitcode msg g e0 15 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ctorTruthInitcode msg g e0 14 (ctorTruthInit_block_15_taken_stack (msg := msg) (R := R)) (ctorTruthInit_block_15_taken_memory (mem := mem)) rdata st C' := by
  exact RD.pack (ctorTruthInit_block_15_taken hF hstack hcond hvalid h)

/-- Final stack for bytecode block summary `ctorTruthInit_block_15_fallthrough`. -/
abbrev ctorTruthInit_block_15_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Final memory for bytecode block summary `ctorTruthInit_block_15_fallthrough`. -/
abbrev ctorTruthInit_block_15_fallthrough_memory {mem : ByteArray} : ByteArray :=
  (writeWord mem (64 : U256) (128 : U256))

/-- Automatically generated RD summary for bytecode block at pc 15. -/
theorem ctorTruthInit_block_15_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork ctorTruthInitcode msg g e0 15 R mem rdata st C)
    : RD fork ctorTruthInitcode msg g e0 26 (ctorTruthInit_block_15_fallthrough_stack (msg := msg) (R := R)) (ctorTruthInit_block_15_fallthrough_memory (mem := mem)) rdata st (C + (30 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have r1 := r0.push1 (128 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r2 := r1.push1 (64 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r3 := r2.mstoreW (op_at hF)
  have r4 := r3.callvalue (op_at hF) (by rd_ov)
  have r5 := r4.dup1 (op_at hF) (by rd_ov)
  have r6 := r5.iszero (op_at hF)
  have r7 := r6.push1 (14 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r8 := r7.jumpiNT (op_at hF) hcond
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ctorTruthInit_block_15_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork ctorTruthInitcode msg g e0 15 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ctorTruthInitcode msg g e0 26 (ctorTruthInit_block_15_fallthrough_stack (msg := msg) (R := R)) (ctorTruthInit_block_15_fallthrough_memory (mem := mem)) rdata st C' := by
  exact RD.pack (ctorTruthInit_block_15_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 26. -/
theorem ctorTruthInit_block_26 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ctorTruthInitcode msg g e0 26 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have r1 := r0.push0 (op_at hF) (by rd_ov)
  have r2 := r1.push0 (op_at hF) (by rd_ov)
  exact RD.genRev r2 (op_at hF)

/-- Final stack for bytecode block summary `ctorTruthInit_block_29_taken`. -/
abbrev ctorTruthInit_block_29_taken_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 29. -/
theorem ctorTruthInit_block_29_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) ≠ 0)
    (hvalid : isValidJumpDest (validJumpDestinations ctorTruthInitcode) 38 = true)
    (h : RD fork ctorTruthInitcode msg g e0 29 (x0 :: R) mem rdata st C)
    : RD fork ctorTruthInitcode msg g e0 38 (ctorTruthInit_block_29_taken_stack (R := R)) mem rdata st (C + (24)) := by
  have r0 := h
  have r1 := r0.jumpdest (op_at hF)
  have r2 := r1.pop (op_at hF)
  have r3 := r2.push1 (4 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r4 := r3.calldatasize (op_at hF) (by rd_ov)
  have r5 := r4.lt (op_at hF)
  have r6 := r5.push1 (38 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r7 := r6.jumpiT (op_at hF) hcond hvalid
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ctorTruthInit_block_29_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) ≠ 0)
    (hvalid : isValidJumpDest (validJumpDestinations ctorTruthInitcode) 38 = true)
    (h : RD fork ctorTruthInitcode msg g e0 29 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ctorTruthInitcode msg g e0 38 (ctorTruthInit_block_29_taken_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ctorTruthInit_block_29_taken hF hstack hcond hvalid h)

/-- Final stack for bytecode block summary `ctorTruthInit_block_29_fallthrough`. -/
abbrev ctorTruthInit_block_29_fallthrough_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 29. -/
theorem ctorTruthInit_block_29_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) = 0)
    (h : RD fork ctorTruthInitcode msg g e0 29 (x0 :: R) mem rdata st C)
    : RD fork ctorTruthInitcode msg g e0 38 (ctorTruthInit_block_29_fallthrough_stack (R := R)) mem rdata st (C + (24)) := by
  have r0 := h
  have r1 := r0.jumpdest (op_at hF)
  have r2 := r1.pop (op_at hF)
  have r3 := r2.push1 (4 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r4 := r3.calldatasize (op_at hF) (by rd_ov)
  have r5 := r4.lt (op_at hF)
  have r6 := r5.push1 (38 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r7 := r6.jumpiNT (op_at hF) hcond
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ctorTruthInit_block_29_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (lessThan (BitVec.ofNat 256 msg.data.size) (4 : U256)) = 0)
    (h : RD fork ctorTruthInitcode msg g e0 29 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ctorTruthInitcode msg g e0 38 (ctorTruthInit_block_29_fallthrough_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ctorTruthInit_block_29_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `ctorTruthInit_block_38_taken`. -/
abbrev ctorTruthInit_block_38_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((bitwiseShr (224 : U256) (loadWord msg.data 0 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 38. -/
theorem ctorTruthInit_block_38_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2661241298 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) ≠ 0)
    (hvalid : isValidJumpDest (validJumpDestinations ctorTruthInitcode) 42 = true)
    (h : RD fork ctorTruthInitcode msg g e0 38 R mem rdata st C)
    : RD fork ctorTruthInitcode msg g e0 42 (ctorTruthInit_block_38_taken_stack (msg := msg) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have r1 := r0.push0 (op_at hF) (by rd_ov)
  have r2 := r1.calldataload (op_at hF)
  have r3 := r2.push1 (224 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r4 := r3.shr (op_at hF)
  have r5 := r4.dup1 (op_at hF) (by rd_ov)
  have r6 := r5.push4 (2661241298 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r7 := r6.eq (op_at hF)
  have r8 := r7.push1 (42 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r9 := r8.jumpiT (op_at hF) hcond hvalid
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ctorTruthInit_block_38_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2661241298 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) ≠ 0)
    (hvalid : isValidJumpDest (validJumpDestinations ctorTruthInitcode) 42 = true)
    (h : RD fork ctorTruthInitcode msg g e0 38 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ctorTruthInitcode msg g e0 42 (ctorTruthInit_block_38_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (ctorTruthInit_block_38_taken hF hstack hcond hvalid h)

/-- Final stack for bytecode block summary `ctorTruthInit_block_38_fallthrough`. -/
abbrev ctorTruthInit_block_38_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((bitwiseShr (224 : U256) (loadWord msg.data 0 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 38. -/
theorem ctorTruthInit_block_38_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2661241298 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) = 0)
    (h : RD fork ctorTruthInitcode msg g e0 38 R mem rdata st C)
    : RD fork ctorTruthInitcode msg g e0 53 (ctorTruthInit_block_38_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have r1 := r0.push0 (op_at hF) (by rd_ov)
  have r2 := r1.calldataload (op_at hF)
  have r3 := r2.push1 (224 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r4 := r3.shr (op_at hF)
  have r5 := r4.dup1 (op_at hF) (by rd_ov)
  have r6 := r5.push4 (2661241298 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r7 := r6.eq (op_at hF)
  have r8 := r7.push1 (42 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r9 := r8.jumpiNT (op_at hF) hcond
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ctorTruthInit_block_38_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (equal (2661241298 : U256) (bitwiseShr (224 : U256) (loadWord msg.data 0 32))) = 0)
    (h : RD fork ctorTruthInitcode msg g e0 38 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ctorTruthInitcode msg g e0 53 (ctorTruthInit_block_38_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (ctorTruthInit_block_38_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 53. -/
theorem ctorTruthInit_block_53 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ctorTruthInitcode msg g e0 53 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have r1 := r0.jumpdest (op_at hF)
  have r2 := r1.push0 (op_at hF) (by rd_ov)
  have r3 := r2.push0 (op_at hF) (by rd_ov)
  exact RD.genRev r3 (op_at hF)

/-- Final stack for bytecode block summary `ctorTruthInit_block_57`. -/
abbrev ctorTruthInit_block_57_stack {R : List U256} : List U256 :=
  ((48 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 57. -/
theorem ctorTruthInit_block_57 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations ctorTruthInitcode) 68 = true)
    (h : RD fork ctorTruthInitcode msg g e0 57 R mem rdata st C)
    : RD fork ctorTruthInitcode msg g e0 68 (ctorTruthInit_block_57_stack (R := R)) mem rdata st (C + (15)) := by
  have r0 := h
  have r1 := r0.jumpdest (op_at hF)
  have r2 := r1.push1 (48 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r3 := r2.push1 (68 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r4 := r3.jump (op_at hF) hvalid
  exact RD.normalizeCounters r4 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ctorTruthInit_block_57_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations ctorTruthInitcode) 68 = true)
    (h : RD fork ctorTruthInitcode msg g e0 57 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ctorTruthInitcode msg g e0 68 (ctorTruthInit_block_57_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ctorTruthInit_block_57 hF hstack hvalid h)

/-- Final stack for bytecode block summary `ctorTruthInit_block_63`. -/
abbrev ctorTruthInit_block_63_stack {x0 : U256} {R : List U256} {m66 : U256} : List U256 :=
  (m66 :: x0 :: (59 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 63. -/
theorem ctorTruthInit_block_63 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m66 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm66 : Holds mem 64 (wordBytes m66))
    (hvalid : isValidJumpDest (validJumpDestinations ctorTruthInitcode) 100 = true)
    (h : RD fork ctorTruthInitcode msg g e0 63 (x0 :: R) mem rdata st C)
    : RD fork ctorTruthInitcode msg g e0 100 (ctorTruthInit_block_63_stack (x0 := x0) (R := R) (m66 := m66)) mem rdata st (C + (27)) := by
  have r0 := h
  have r1 := r0.jumpdest (op_at hF)
  have r2 := r1.push1 (64 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r3 := r2.mloadHolds (op_at hF) hm66
  have r4 := r3.push1 (59 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r5 := r4.swap2 (op_at hF)
  have r6 := r5.swap1 (op_at hF)
  have r7 := r6.push1 (100 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r8 := r7.jump (op_at hF) hvalid
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ctorTruthInit_block_63_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m66 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm66 : Holds mem 64 (wordBytes m66))
    (hvalid : isValidJumpDest (validJumpDestinations ctorTruthInitcode) 100 = true)
    (h : RD fork ctorTruthInitcode msg g e0 63 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ctorTruthInitcode msg g e0 100 (ctorTruthInit_block_63_stack (x0 := x0) (R := R) (m66 := m66)) mem rdata st C' := by
  exact RD.pack (ctorTruthInit_block_63 hF hstack hm66 hvalid h)

/-- Automatically generated RD summary for bytecode block at pc 74. -/
theorem ctorTruthInit_block_74 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m77 : U256} {out : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hm77 : Holds mem 64 (wordBytes m77))
    (hret : Holds mem m77.toNat out)
    (hretsize : out.size = (x0 - m77).toNat)
    (h : RD fork ctorTruthInitcode msg g e0 74 (x0 :: R) mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have r1 := r0.jumpdest (op_at hF)
  have r2 := r1.push1 (64 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r3 := r2.mloadHolds (op_at hF) hm77
  have r4 := r3.dup1 (op_at hF) (by rd_ov)
  have r5 := r4.swap2 (op_at hF)
  have r6 := r5.sub (op_at hF)
  have r7 := r6.swap1 (op_at hF)
  exact r7.retHolds (op_at hF) hret hretsize

/-- Final stack for bytecode block summary `ctorTruthInit_block_83`. -/
abbrev ctorTruthInit_block_83_stack {R : List U256} : List U256 :=
  ((1 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 83. -/
theorem ctorTruthInit_block_83 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations ctorTruthInitcode) x0.toNat = true)
    (h : RD fork ctorTruthInitcode msg g e0 83 (x0 :: R) mem rdata st C)
    : RD fork ctorTruthInitcode msg g e0 x0.toNat (ctorTruthInit_block_83_stack (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have r1 := r0.jumpdest (op_at hF)
  have r2 := r1.push0 (op_at hF) (by rd_ov)
  have r3 := r2.push1 (1 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r4 := r3.swap1 (op_at hF)
  have r5 := r4.pop (op_at hF)
  have r6 := r5.swap1 (op_at hF)
  have r7 := r6.jump (op_at hF) hvalid
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ctorTruthInit_block_83_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations ctorTruthInitcode) x0.toNat = true)
    (h : RD fork ctorTruthInitcode msg g e0 83 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ctorTruthInitcode msg g e0 x0.toNat (ctorTruthInit_block_83_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ctorTruthInit_block_83 hF hstack hvalid h)

/-- Final stack for bytecode block summary `ctorTruthInit_block_91`. -/
abbrev ctorTruthInit_block_91_stack {x0 : U256} {R : List U256} : List U256 :=
  ((isZero (isZero x0)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 91. -/
theorem ctorTruthInit_block_91 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations ctorTruthInitcode) x1.toNat = true)
    (h : RD fork ctorTruthInitcode msg g e0 91 (x0 :: x1 :: R) mem rdata st C)
    : RD fork ctorTruthInitcode msg g e0 x1.toNat (ctorTruthInit_block_91_stack (x0 := x0) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have r1 := r0.jumpdest (op_at hF)
  have r2 := r1.push0 (op_at hF) (by rd_ov)
  have r3 := r2.dup2 (op_at hF) (by rd_ov)
  have r4 := r3.iszero (op_at hF)
  have r5 := r4.iszero (op_at hF)
  have r6 := r5.swap1 (op_at hF)
  have r7 := r6.pop (op_at hF)
  have r8 := r7.swap2 (op_at hF)
  have r9 := r8.swap1 (op_at hF)
  have r10 := r9.pop (op_at hF)
  have r11 := r10.jump (op_at hF) hvalid
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ctorTruthInit_block_91_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations ctorTruthInitcode) x1.toNat = true)
    (h : RD fork ctorTruthInitcode msg g e0 91 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ctorTruthInitcode msg g e0 x1.toNat (ctorTruthInit_block_91_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (ctorTruthInit_block_91 hF hstack hvalid h)

/-- Final stack for bytecode block summary `ctorTruthInit_block_102`. -/
abbrev ctorTruthInit_block_102_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (94 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 102. -/
theorem ctorTruthInit_block_102 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations ctorTruthInitcode) 76 = true)
    (h : RD fork ctorTruthInitcode msg g e0 102 (x0 :: R) mem rdata st C)
    : RD fork ctorTruthInitcode msg g e0 76 (ctorTruthInit_block_102_stack (x0 := x0) (R := R)) mem rdata st (C + (18)) := by
  have r0 := h
  have r1 := r0.jumpdest (op_at hF)
  have r2 := r1.push1 (94 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r3 := r2.dup2 (op_at hF) (by rd_ov)
  have r4 := r3.push1 (76 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r5 := r4.jump (op_at hF) hvalid
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ctorTruthInit_block_102_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations ctorTruthInitcode) 76 = true)
    (h : RD fork ctorTruthInitcode msg g e0 102 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ctorTruthInitcode msg g e0 76 (ctorTruthInit_block_102_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (ctorTruthInit_block_102 hF hstack hvalid h)

/-- Final stack for bytecode block summary `ctorTruthInit_block_109`. -/
abbrev ctorTruthInit_block_109_stack {R : List U256} : List U256 :=
  R

/-- Final memory for bytecode block summary `ctorTruthInit_block_109`. -/
abbrev ctorTruthInit_block_109_memory {mem : ByteArray} {x0 : U256} {x2 : U256} : ByteArray :=
  (writeWord mem x2 x0)

/-- Automatically generated RD summary for bytecode block at pc 109. -/
theorem ctorTruthInit_block_109 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations ctorTruthInitcode) x3.toNat = true)
    (h : RD fork ctorTruthInitcode msg g e0 109 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork ctorTruthInitcode msg g e0 x3.toNat (ctorTruthInit_block_109_stack (R := R)) (ctorTruthInit_block_109_memory (mem := mem) (x0 := x0) (x2 := x2)) rdata st (C + (19 + growCost mem [(x2, 32)])) := by
  have r0 := h
  have r1 := r0.jumpdest (op_at hF)
  have r2 := r1.dup3 (op_at hF) (by rd_ov)
  have r3 := r2.mstoreW (op_at hF)
  have r4 := r3.pop (op_at hF)
  have r5 := r4.pop (op_at hF)
  have r6 := r5.jump (op_at hF) hvalid
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ctorTruthInit_block_109_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations ctorTruthInitcode) x3.toNat = true)
    (h : RD fork ctorTruthInitcode msg g e0 109 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ctorTruthInitcode msg g e0 x3.toNat (ctorTruthInit_block_109_stack (R := R)) (ctorTruthInit_block_109_memory (mem := mem) (x0 := x0) (x2 := x2)) rdata st C' := by
  exact RD.pack (ctorTruthInit_block_109 hF hstack hvalid h)

/-- Final stack for bytecode block summary `ctorTruthInit_block_115`. -/
abbrev ctorTruthInit_block_115_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  (x1 :: (x0 + (0 : U256)) :: (117 : U256) :: (x0 + (32 : U256)) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 115. -/
theorem ctorTruthInit_block_115 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations ctorTruthInitcode) 87 = true)
    (h : RD fork ctorTruthInitcode msg g e0 115 (x0 :: x1 :: R) mem rdata st C)
    : RD fork ctorTruthInitcode msg g e0 87 (ctorTruthInit_block_115_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (42)) := by
  have r0 := h
  have r1 := r0.jumpdest (op_at hF)
  have r2 := r1.push0 (op_at hF) (by rd_ov)
  have r3 := r2.push1 (32 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r4 := r3.dup3 (op_at hF) (by rd_ov)
  have r5 := r4.add (op_at hF)
  have r6 := r5.swap1 (op_at hF)
  have r7 := r6.pop (op_at hF)
  have r8 := r7.push1 (117 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r9 := r8.push0 (op_at hF) (by rd_ov)
  have r10 := r9.dup4 (op_at hF) (by rd_ov)
  have r11 := r10.add (op_at hF)
  have r12 := r11.dup5 (op_at hF) (by rd_ov)
  have r13 := r12.push1 (87 : U256) (op_at hF) (by decide +kernel) (by rd_ov)
  have r14 := r13.jump (op_at hF) hvalid
  exact RD.normalizeCounters r14 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ctorTruthInit_block_115_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations ctorTruthInitcode) 87 = true)
    (h : RD fork ctorTruthInitcode msg g e0 115 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ctorTruthInitcode msg g e0 87 (ctorTruthInit_block_115_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ctorTruthInit_block_115 hF hstack hvalid h)

/-- Final stack for bytecode block summary `ctorTruthInit_block_132`. -/
abbrev ctorTruthInit_block_132_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 132. -/
theorem ctorTruthInit_block_132 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations ctorTruthInitcode) x3.toNat = true)
    (h : RD fork ctorTruthInitcode msg g e0 132 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork ctorTruthInitcode msg g e0 x3.toNat (ctorTruthInit_block_132_stack (x0 := x0) (R := R)) mem rdata st (C + (19)) := by
  have r0 := h
  have r1 := r0.jumpdest (op_at hF)
  have r2 := r1.swap3 (op_at hF)
  have r3 := r2.swap2 (op_at hF)
  have r4 := r3.pop (op_at hF)
  have r5 := r4.pop (op_at hF)
  have r6 := r5.jump (op_at hF) hvalid
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ctorTruthInit_block_132_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations ctorTruthInitcode) x3.toNat = true)
    (h : RD fork ctorTruthInitcode msg g e0 132 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ctorTruthInitcode msg g e0 x3.toNat (ctorTruthInit_block_132_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (ctorTruthInit_block_132 hF hvalid h)

end Examples.CtorTruth.InitcodeBlocks
