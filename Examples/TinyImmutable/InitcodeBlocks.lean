import Reasoning.Reach
import Reasoning.Memory
import Reasoning.JumpDest
import Examples.TinyImmutable.CreationBytecode

namespace Examples.TinyImmutable.InitcodeBlocks

open EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

/-- Closes a counter equation, reducing `(n : U256).toNat` literals if needed. -/
local macro "rd_counters" : tactic => `(tactic| first | omega | (simp only [BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat, Nat.reduceMod, Nat.reducePow]; omega))

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `tinyImmutableInit_block_0_taken`. -/
abbrev tinyImmutableInit_block_0_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Final memory for bytecode block summary `tinyImmutableInit_block_0_taken`. -/
abbrev tinyImmutableInit_block_0_taken_memory {mem : ByteArray} : ByteArray :=
  (writeWord mem (64 : U256) (192 : U256))

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem tinyImmutableInit_block_0_taken (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 0 R mem rdata st C)
    : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 15 (tinyImmutableInit_block_0_taken_stack (msg := msg) (R := R)) (tinyImmutableInit_block_0_taken_memory (mem := mem)) rdata st (C + (30 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.CreationBytecode.decodes_code tail hF (t := 0) rfl
  have r1 := r0.push1 (192 : U256) d0.head d0.data (by rd_ov)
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
  have r8 := r7.jumpiT d7.head hcond (Examples.TinyImmutable.CreationBytecode.jumpdest_code tail (t := 15) rfl rfl)
  exact RD.normalizeCounters r8 (by rd_counters)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutableInit_block_0_taken_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 15 (tinyImmutableInit_block_0_taken_stack (msg := msg) (R := R)) (tinyImmutableInit_block_0_taken_memory (mem := mem)) rdata st C' := by
  exact RD.pack (tinyImmutableInit_block_0_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `tinyImmutableInit_block_0_fallthrough`. -/
abbrev tinyImmutableInit_block_0_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Final memory for bytecode block summary `tinyImmutableInit_block_0_fallthrough`. -/
abbrev tinyImmutableInit_block_0_fallthrough_memory {mem : ByteArray} : ByteArray :=
  (writeWord mem (64 : U256) (192 : U256))

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem tinyImmutableInit_block_0_fallthrough (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 0 R mem rdata st C)
    : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 12 (tinyImmutableInit_block_0_fallthrough_stack (msg := msg) (R := R)) (tinyImmutableInit_block_0_fallthrough_memory (mem := mem)) rdata st (C + (30 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.CreationBytecode.decodes_code tail hF (t := 0) rfl
  have r1 := r0.push1 (192 : U256) d0.head d0.data (by rd_ov)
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
  exact RD.normalizeCounters r8 (by rd_counters)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutableInit_block_0_fallthrough_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 12 (tinyImmutableInit_block_0_fallthrough_stack (msg := msg) (R := R)) (tinyImmutableInit_block_0_fallthrough_memory (mem := mem)) rdata st C' := by
  exact RD.pack (tinyImmutableInit_block_0_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 12. -/
theorem tinyImmutableInit_block_12 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 12 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.TinyImmutable.CreationBytecode.decodes_code tail hF (t := 0) rfl).drop 8 12 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `tinyImmutableInit_block_15`. -/
abbrev tinyImmutableInit_block_15_stack {tail : ByteArray} {R : List U256} {m19 : U256} : List U256 :=
  (m19 :: (m19 + ((BitVec.ofNat 256 (TinyImmutable.tinyImmutableCreationBytecode ++ tail).size) - (634 : U256))) :: (46 : U256) :: R)

/-- Final memory for bytecode block summary `tinyImmutableInit_block_15`. -/
abbrev tinyImmutableInit_block_15_memory {tail : ByteArray} {mem : ByteArray} {m19 : U256} : ByteArray :=
  (writeWord (memoryWrite (grow mem [(m19, ((BitVec.ofNat 256 (TinyImmutable.tinyImmutableCreationBytecode ++ tail).size) - (634 : U256)))]) m19.toNat ⟨(bufferRead (TinyImmutable.tinyImmutableCreationBytecode ++ tail) 634 ((BitVec.ofNat 256 (TinyImmutable.tinyImmutableCreationBytecode ++ tail).size) - (634 : U256)).toNat).toArray⟩) (64 : U256) (m19 + ((BitVec.ofNat 256 (TinyImmutable.tinyImmutableCreationBytecode ++ tail).size) - (634 : U256))))

/-- Automatically generated RD summary for bytecode block at pc 15. -/
theorem tinyImmutableInit_block_15 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m19 : U256}
    (hstack : R.length + 5 ≤ 1024)
    (hm19 : Holds mem 64 (wordBytes m19))
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 15 (x0 :: R) mem rdata st C)
    : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 79 (tinyImmutableInit_block_15_stack (tail := tail) (R := R) (m19 := m19)) (tinyImmutableInit_block_15_memory (tail := tail) (mem := mem) (m19 := m19)) rdata st (C + (64 + 3 * wordCount ((BitVec.ofNat 256 (TinyImmutable.tinyImmutableCreationBytecode ++ tail).size) - (634 : U256)).toNat + growCost mem [(m19, ((BitVec.ofNat 256 (TinyImmutable.tinyImmutableCreationBytecode ++ tail).size) - (634 : U256)))] + growCost (memoryWrite (grow mem [(m19, ((BitVec.ofNat 256 (TinyImmutable.tinyImmutableCreationBytecode ++ tail).size) - (634 : U256)))]) m19.toNat ⟨(bufferRead (TinyImmutable.tinyImmutableCreationBytecode ++ tail) 634 ((BitVec.ofNat 256 (TinyImmutable.tinyImmutableCreationBytecode ++ tail).size) - (634 : U256)).toNat).toArray⟩) [((64 : U256), 32)])) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.CreationBytecode.decodes_code tail hF (t := 15) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (64 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.mloadHolds d3.head hm19
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (634 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.codesize d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.sub d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.dup1 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (634 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.dup4 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := RD.genCodecopy r10 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.dup2 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.add d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (64 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.dup2 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap1 d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.mstoreW d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (46 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.swap2 d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.push2 (79 : U256) d19.head d19.data (by rd_ov)
  have d20 := d19.next 3 rfl
  have r21 := r20.jump d20.head (Examples.TinyImmutable.CreationBytecode.jumpdest_code tail (t := 79) rfl rfl)
  exact RD.normalizeCounters r21 (by rd_counters)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutableInit_block_15_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m19 : U256}
    (hstack : R.length + 5 ≤ 1024)
    (hm19 : Holds mem 64 (wordBytes m19))
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 15 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 79 (tinyImmutableInit_block_15_stack (tail := tail) (R := R) (m19 := m19)) (tinyImmutableInit_block_15_memory (tail := tail) (mem := mem) (m19 := m19)) rdata st C' := by
  exact RD.pack (tinyImmutableInit_block_15 hF hstack hm19 h)

/-- Final memory for bytecode block summary `tinyImmutableInit_block_46_taken`. -/
abbrev tinyImmutableInit_block_46_taken_memory {mem : ByteArray} {x2 : U256} : ByteArray :=
  (writeWord mem (128 : U256) (bitwiseAnd x2 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))))

/-- Automatically generated RD summary for bytecode block at pc 46. -/
theorem tinyImmutableInit_block_46_taken (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero x0) ≠ 0)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 46 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 71 (x0 :: x1 :: x2 :: R) (tinyImmutableInit_block_46_taken_memory (mem := mem) (x2 := x2)) rdata st (C + (47 + growCost mem [((128 : U256), 32)])) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.CreationBytecode.decodes_code tail hF (t := 46) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (1 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (160 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.dup4 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.and d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (128 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.mstoreW d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup1 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.iszero d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (71 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jumpiT d13.head hcond (Examples.TinyImmutable.CreationBytecode.jumpdest_code tail (t := 71) rfl rfl)
  exact RD.normalizeCounters r14 (by rd_counters)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutableInit_block_46_taken_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero x0) ≠ 0)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 46 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 71 (x0 :: x1 :: x2 :: R) (tinyImmutableInit_block_46_taken_memory (mem := mem) (x2 := x2)) rdata st C' := by
  exact RD.pack (tinyImmutableInit_block_46_taken hF hstack hcond h)

/-- Final memory for bytecode block summary `tinyImmutableInit_block_46_fallthrough`. -/
abbrev tinyImmutableInit_block_46_fallthrough_memory {mem : ByteArray} {x2 : U256} : ByteArray :=
  (writeWord mem (128 : U256) (bitwiseAnd x2 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))))

/-- Automatically generated RD summary for bytecode block at pc 46. -/
theorem tinyImmutableInit_block_46_fallthrough (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero x0) = 0)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 46 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 66 (x0 :: x1 :: x2 :: R) (tinyImmutableInit_block_46_fallthrough_memory (mem := mem) (x2 := x2)) rdata st (C + (47 + growCost mem [((128 : U256), 32)])) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.CreationBytecode.decodes_code tail hF (t := 46) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (1 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (160 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.dup4 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.and d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (128 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.mstoreW d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup1 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.iszero d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (71 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jumpiNT d13.head hcond
  exact RD.normalizeCounters r14 (by rd_counters)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutableInit_block_46_fallthrough_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero x0) = 0)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 46 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 66 (x0 :: x1 :: x2 :: R) (tinyImmutableInit_block_46_fallthrough_memory (mem := mem) (x2 := x2)) rdata st C' := by
  exact RD.pack (tinyImmutableInit_block_46_fallthrough hF hstack hcond h)

/-- Final memory for bytecode block summary `tinyImmutableInit_block_66`. -/
abbrev tinyImmutableInit_block_66_memory {mem : ByteArray} {x1 : U256} : ByteArray :=
  (writeWord mem (160 : U256) x1)

/-- Automatically generated RD summary for bytecode block at pc 66. -/
theorem tinyImmutableInit_block_66 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 66 (x0 :: x1 :: R) mem rdata st C)
    : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 71 (x0 :: x1 :: R) (tinyImmutableInit_block_66_memory (mem := mem) (x1 := x1)) rdata st (C + (12 + growCost mem [((160 : U256), 32)])) := by
  have r0 := h
  have d0 := (Examples.TinyImmutable.CreationBytecode.decodes_code tail hF (t := 46) rfl).drop 14 66 rfl
  have r1 := r0.push1 (160 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup3 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.mstoreW d3.head
  exact RD.normalizeCounters r4 (by rd_counters)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutableInit_block_66_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 66 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 71 (x0 :: x1 :: R) (tinyImmutableInit_block_66_memory (mem := mem) (x1 := x1)) rdata st C' := by
  exact RD.pack (tinyImmutableInit_block_66 hF hstack h)

/-- Final stack for bytecode block summary `tinyImmutableInit_block_71`. -/
abbrev tinyImmutableInit_block_71_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 71. -/
theorem tinyImmutableInit_block_71 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 71 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 158 (tinyImmutableInit_block_71_stack (R := R)) mem rdata st (C + (18)) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.CreationBytecode.decodes_code tail hF (t := 71) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (158 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jump d5.head (Examples.TinyImmutable.CreationBytecode.jumpdest_code tail (t := 158) rfl rfl)
  exact RD.normalizeCounters r6 (by rd_counters)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutableInit_block_71_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 71 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 158 (tinyImmutableInit_block_71_stack (R := R)) mem rdata st C' := by
  exact RD.pack (tinyImmutableInit_block_71 hF hstack h)

/-- Final stack for bytecode block summary `tinyImmutableInit_block_79_taken`. -/
abbrev tinyImmutableInit_block_79_taken_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: (0 : U256) :: (0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 79. -/
theorem tinyImmutableInit_block_79_taken (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (96 : U256))) ≠ 0)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 79 (x0 :: x1 :: R) mem rdata st C)
    : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 97 (tinyImmutableInit_block_79_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (38)) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.CreationBytecode.decodes_code tail hF (t := 79) rfl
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
  have r11 := r10.push2 (97 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jumpiT d11.head hcond (Examples.TinyImmutable.CreationBytecode.jumpdest_code tail (t := 97) rfl rfl)
  exact RD.normalizeCounters r12 (by rd_counters)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutableInit_block_79_taken_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (96 : U256))) ≠ 0)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 79 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 97 (tinyImmutableInit_block_79_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (tinyImmutableInit_block_79_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `tinyImmutableInit_block_79_fallthrough`. -/
abbrev tinyImmutableInit_block_79_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: (0 : U256) :: (0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 79. -/
theorem tinyImmutableInit_block_79_fallthrough (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (96 : U256))) = 0)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 79 (x0 :: x1 :: R) mem rdata st C)
    : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 94 (tinyImmutableInit_block_79_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (38)) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.CreationBytecode.decodes_code tail hF (t := 79) rfl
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
  have r11 := r10.push2 (97 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jumpiNT d11.head hcond
  exact RD.normalizeCounters r12 (by rd_counters)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutableInit_block_79_fallthrough_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (96 : U256))) = 0)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 79 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 94 (tinyImmutableInit_block_79_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (tinyImmutableInit_block_79_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 94. -/
theorem tinyImmutableInit_block_94 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 94 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.TinyImmutable.CreationBytecode.decodes_code tail hF (t := 79) rfl).drop 12 94 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `tinyImmutableInit_block_97_taken`. -/
abbrev tinyImmutableInit_block_97_taken_stack {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {R : List U256} {m99 : U256} : List U256 :=
  (m99 :: x0 :: x1 :: x2 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 97. -/
theorem tinyImmutableInit_block_97_taken (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256} {m99 : U256}
    (hstack : R.length + 8 ≤ 1024)
    (hm99 : Holds mem x3.toNat (wordBytes m99))
    (hcond : (equal m99 (bitwiseAnd m99 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) ≠ 0)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 97 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 119 (tinyImmutableInit_block_97_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R) (m99 := m99)) mem rdata st (C + (47)) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.CreationBytecode.decodes_code tail hF (t := 97) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup4 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.mloadHolds d2.head hm99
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
  have r13 := r12.push2 (119 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jumpiT d13.head hcond (Examples.TinyImmutable.CreationBytecode.jumpdest_code tail (t := 119) rfl rfl)
  exact RD.normalizeCounters r14 (by rd_counters)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutableInit_block_97_taken_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256} {m99 : U256}
    (hstack : R.length + 8 ≤ 1024)
    (hm99 : Holds mem x3.toNat (wordBytes m99))
    (hcond : (equal m99 (bitwiseAnd m99 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) ≠ 0)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 97 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 119 (tinyImmutableInit_block_97_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R) (m99 := m99)) mem rdata st C' := by
  exact RD.pack (tinyImmutableInit_block_97_taken hF hstack hm99 hcond h)

/-- Final stack for bytecode block summary `tinyImmutableInit_block_97_fallthrough`. -/
abbrev tinyImmutableInit_block_97_fallthrough_stack {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {R : List U256} {m99 : U256} : List U256 :=
  (m99 :: x0 :: x1 :: x2 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 97. -/
theorem tinyImmutableInit_block_97_fallthrough (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256} {m99 : U256}
    (hstack : R.length + 8 ≤ 1024)
    (hm99 : Holds mem x3.toNat (wordBytes m99))
    (hcond : (equal m99 (bitwiseAnd m99 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) = 0)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 97 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 116 (tinyImmutableInit_block_97_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R) (m99 := m99)) mem rdata st (C + (47)) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.CreationBytecode.decodes_code tail hF (t := 97) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup4 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.mloadHolds d2.head hm99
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
  have r13 := r12.push2 (119 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jumpiNT d13.head hcond
  exact RD.normalizeCounters r14 (by rd_counters)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutableInit_block_97_fallthrough_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256} {m99 : U256}
    (hstack : R.length + 8 ≤ 1024)
    (hm99 : Holds mem x3.toNat (wordBytes m99))
    (hcond : (equal m99 (bitwiseAnd m99 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) = 0)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 97 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 116 (tinyImmutableInit_block_97_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R) (m99 := m99)) mem rdata st C' := by
  exact RD.pack (tinyImmutableInit_block_97_fallthrough hF hstack hm99 hcond h)

/-- Automatically generated RD summary for bytecode block at pc 116. -/
theorem tinyImmutableInit_block_116 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 116 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.TinyImmutable.CreationBytecode.decodes_code tail hF (t := 97) rfl).drop 14 116 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `tinyImmutableInit_block_119_taken`. -/
abbrev tinyImmutableInit_block_119_taken_stack {x0 : U256} {x1 : U256} {x4 : U256} {R : List U256} {m124 : U256} {m129 : U256} : List U256 :=
  (m129 :: x1 :: m124 :: x0 :: x4 :: R)

/-- Automatically generated RD summary for bytecode block at pc 119. -/
theorem tinyImmutableInit_block_119_taken (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256} {m124 m129 : U256}
    (hstack : R.length + 8 ≤ 1024)
    (hm124 : Holds mem (x4 + (32 : U256)).toNat (wordBytes m124))
    (hm129 : Holds mem (x4 + (64 : U256)).toNat (wordBytes m129))
    (hcond : (equal m129 (isZero (isZero m129))) ≠ 0)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 119 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 147 (tinyImmutableInit_block_119_taken_stack (x0 := x0) (x1 := x1) (x4 := x4) (R := R) (m124 := m124) (m129 := m129)) mem rdata st (C + (66)) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.CreationBytecode.decodes_code tail hF (t := 119) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (32 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup6 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.mloadHolds d4.head hm124
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (64 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup7 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.mloadHolds d8.head hm129
  have d9 := d8.next 1 rfl
  have r10 := r9.swap2 d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.swap5 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.pop d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.swap3 d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.pop d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.dup1 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.iszero d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.iszero d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.dup2 d17.head (by rd_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.eq d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.push2 (147 : U256) d19.head d19.data (by rd_ov)
  have d20 := d19.next 3 rfl
  have r21 := r20.jumpiT d20.head hcond (Examples.TinyImmutable.CreationBytecode.jumpdest_code tail (t := 147) rfl rfl)
  exact RD.normalizeCounters r21 (by rd_counters)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutableInit_block_119_taken_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256} {m124 m129 : U256}
    (hstack : R.length + 8 ≤ 1024)
    (hm124 : Holds mem (x4 + (32 : U256)).toNat (wordBytes m124))
    (hm129 : Holds mem (x4 + (64 : U256)).toNat (wordBytes m129))
    (hcond : (equal m129 (isZero (isZero m129))) ≠ 0)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 119 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 147 (tinyImmutableInit_block_119_taken_stack (x0 := x0) (x1 := x1) (x4 := x4) (R := R) (m124 := m124) (m129 := m129)) mem rdata st C' := by
  exact RD.pack (tinyImmutableInit_block_119_taken hF hstack hm124 hm129 hcond h)

/-- Final stack for bytecode block summary `tinyImmutableInit_block_119_fallthrough`. -/
abbrev tinyImmutableInit_block_119_fallthrough_stack {x0 : U256} {x1 : U256} {x4 : U256} {R : List U256} {m124 : U256} {m129 : U256} : List U256 :=
  (m129 :: x1 :: m124 :: x0 :: x4 :: R)

/-- Automatically generated RD summary for bytecode block at pc 119. -/
theorem tinyImmutableInit_block_119_fallthrough (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256} {m124 m129 : U256}
    (hstack : R.length + 8 ≤ 1024)
    (hm124 : Holds mem (x4 + (32 : U256)).toNat (wordBytes m124))
    (hm129 : Holds mem (x4 + (64 : U256)).toNat (wordBytes m129))
    (hcond : (equal m129 (isZero (isZero m129))) = 0)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 119 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 144 (tinyImmutableInit_block_119_fallthrough_stack (x0 := x0) (x1 := x1) (x4 := x4) (R := R) (m124 := m124) (m129 := m129)) mem rdata st (C + (66)) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.CreationBytecode.decodes_code tail hF (t := 119) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (32 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup6 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.mloadHolds d4.head hm124
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (64 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup7 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.mloadHolds d8.head hm129
  have d9 := d8.next 1 rfl
  have r10 := r9.swap2 d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.swap5 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.pop d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.swap3 d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.pop d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.dup1 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.iszero d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.iszero d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.dup2 d17.head (by rd_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.eq d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.push2 (147 : U256) d19.head d19.data (by rd_ov)
  have d20 := d19.next 3 rfl
  have r21 := r20.jumpiNT d20.head hcond
  exact RD.normalizeCounters r21 (by rd_counters)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutableInit_block_119_fallthrough_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256} {m124 m129 : U256}
    (hstack : R.length + 8 ≤ 1024)
    (hm124 : Holds mem (x4 + (32 : U256)).toNat (wordBytes m124))
    (hm129 : Holds mem (x4 + (64 : U256)).toNat (wordBytes m129))
    (hcond : (equal m129 (isZero (isZero m129))) = 0)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 119 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 144 (tinyImmutableInit_block_119_fallthrough_stack (x0 := x0) (x1 := x1) (x4 := x4) (R := R) (m124 := m124) (m129 := m129)) mem rdata st C' := by
  exact RD.pack (tinyImmutableInit_block_119_fallthrough hF hstack hm124 hm129 hcond h)

/-- Automatically generated RD summary for bytecode block at pc 144. -/
theorem tinyImmutableInit_block_144 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 144 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.TinyImmutable.CreationBytecode.decodes_code tail hF (t := 119) rfl).drop 21 144 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `tinyImmutableInit_block_147`. -/
abbrev tinyImmutableInit_block_147_stack {x0 : U256} {x2 : U256} {x3 : U256} {R : List U256} : List U256 :=
  (x0 :: x2 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 147. -/
theorem tinyImmutableInit_block_147 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations (TinyImmutable.tinyImmutableCreationBytecode ++ tail)) x6.toNat = true)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 147 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 x6.toNat (tinyImmutableInit_block_147_stack (x0 := x0) (x2 := x2) (x3 := x3) (R := R)) mem rdata st (C + (32)) := by
  have r0 := h
  have d0 := Examples.TinyImmutable.CreationBytecode.decodes_code tail hF (t := 147) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap3 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.swap3 d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.pop d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.swap3 d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.jump d10.head hvalid
  exact RD.normalizeCounters r11 (by rd_counters)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem tinyImmutableInit_block_147_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations (TinyImmutable.tinyImmutableCreationBytecode ++ tail)) x6.toNat = true)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 147 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 x6.toNat (tinyImmutableInit_block_147_stack (x0 := x0) (x2 := x2) (x3 := x3) (R := R)) mem rdata st C' := by
  exact RD.pack (tinyImmutableInit_block_147 hF hstack hvalid h)

/-- Automatically generated RD summary for bytecode block at pc 158. -/
theorem tinyImmutableInit_block_158 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m161 m164 : U256} {out : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hm161 : Holds mem 128 (wordBytes m161))
    (hm164 : Holds mem 160 (wordBytes m164))
    (hret : Holds (writeWord (writeWord (writeWord (writeWord (memoryWrite (grow mem [((0 : U256), (432 : U256))]) 0 ⟨(bufferRead (TinyImmutable.tinyImmutableCreationBytecode ++ tail) 202 432).toArray⟩) ((186 : U256) + (0 : U256)) m164) ((361 : U256) + (0 : U256)) m164) ((72 : U256) + (0 : U256)) m161) ((245 : U256) + (0 : U256)) m161) 0 out)
    (hretsize : out.size = 432)
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 158 R mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have d0 := Examples.TinyImmutable.CreationBytecode.decodes_code tail hF (t := 158) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (128 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm161
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (160 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.mloadHolds d4.head hm164
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (432 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.push2 (202 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push0 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genCodecopy r8 d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push0 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup2 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (186 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.add d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.mstoreW d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (361 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.add d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.mstoreW d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.push0 d18.head (by rd_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup2 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup2 d20.head (by rd_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push1 (72 : U256) d21.head d21.data (by rd_ov)
  have d22 := d21.next 2 rfl
  have r23 := r22.add d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.mstoreW d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.push1 (245 : U256) d24.head d24.data (by rd_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.add d25.head
  have d26 := d25.next 1 rfl
  have r27 := r26.mstoreW d26.head
  have d27 := d26.next 1 rfl
  have r28 := r27.push2 (432 : U256) d27.head d27.data (by rd_ov)
  have d28 := d27.next 3 rfl
  have r29 := r28.push0 d28.head (by rd_ov)
  have d29 := d28.next 1 rfl
  exact r29.retHolds d29.head hret hretsize

/-- Automatically generated RD summary for bytecode block at pc 201. -/
theorem tinyImmutableInit_block_201 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork (TinyImmutable.tinyImmutableCreationBytecode ++ tail) msg g e0 201 R mem rdata st C)
    : RDinvalid fork msg e0 := by
  have r0 := h
  have d0 := (Examples.TinyImmutable.CreationBytecode.decodes_code tail hF (t := 158) rfl).drop 30 201 rfl
  exact RD.invalid r0 d0.data.fst d0.data.snd

end Examples.TinyImmutable.InitcodeBlocks
