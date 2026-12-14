import Reasoning.Reach
import Reasoning.Memory
import Reasoning.JumpDest
import Examples.VyperImmutable.CreationBytecode

namespace immutableCreationBlocks

open EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

set_option maxRecDepth 10000

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem immutableCreation_block_0_taken (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m2 : U256}
    (hstack : R.length + 2 ≤ 1024)
    (hm2 : Holds mem 207 (wordBytes m2))
    (hcond : msg.value ≠ 0)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 0 R mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 88 R mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.VyperImmutable.CreationBytecode.decodes_code tail hF (t := 0) rfl
  have r1 := r0.push1 (207 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mloadHolds d1.head hm2
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (88 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.VyperImmutable.CreationBytecode.jumpdest_code tail (t := 88) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem immutableCreation_block_0_taken_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m2 : U256}
    (hstack : R.length + 2 ≤ 1024)
    (hm2 : Holds mem 207 (wordBytes m2))
    (hcond : msg.value ≠ 0)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 88 R mem rdata st C' := by
  exact RD.pack (immutableCreation_block_0_taken hF hstack hm2 hcond h)

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem immutableCreation_block_0_fallthrough (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m2 : U256}
    (hstack : R.length + 2 ≤ 1024)
    (hm2 : Holds mem 207 (wordBytes m2))
    (hcond : msg.value = 0)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 0 R mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 9 R mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.VyperImmutable.CreationBytecode.decodes_code tail hF (t := 0) rfl
  have r1 := r0.push1 (207 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mloadHolds d1.head hm2
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (88 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem immutableCreation_block_0_fallthrough_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m2 : U256}
    (hstack : R.length + 2 ≤ 1024)
    (hm2 : Holds mem 207 (wordBytes m2))
    (hcond : msg.value = 0)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 9 R mem rdata st C' := by
  exact RD.pack (immutableCreation_block_0_fallthrough hF hstack hm2 hcond h)

/-- Final stack for bytecode block summary `immutableCreation_block_9_taken`. -/
abbrev immutableCreation_block_9_taken_stack {R : List U256} {m17 : U256} : List U256 :=
  (m17 :: R)

/-- Final memory for bytecode block summary `immutableCreation_block_9_taken`. -/
abbrev immutableCreation_block_9_taken_memory {tail : ByteArray} {mem : ByteArray} : ByteArray :=
  (memoryWrite (grow mem [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (Examples.VyperImmutable.immutableCreationBytecode ++ tail) 235 32).toArray⟩)

/-- Automatically generated RD summary for bytecode block at pc 9. -/
theorem immutableCreation_block_9_taken (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m17 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm17 : Holds (memoryWrite (grow mem [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (Examples.VyperImmutable.immutableCreationBytecode ++ tail) 235 32).toArray⟩) 0 (wordBytes m17))
    (hcond : (bitwiseShr (160 : U256) m17) ≠ 0)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 9 R mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 88 (immutableCreation_block_9_taken_stack (R := R) (m17 := m17)) (immutableCreation_block_9_taken_memory (tail := tail) (mem := mem)) rdata st (C + (38 + 3 * wordCount (32 : U256).toNat + growCost mem [((0 : U256), (32 : U256))])) := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.CreationBytecode.decodes_code tail hF (t := 0) rfl).drop 6 9 rfl
  have r1 := r0.push1 (32 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push2 (235 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genCodecopy r3 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.mloadHolds d5.head hm17
  have d6 := d5.next 1 rfl
  have r7 := r6.dup1 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (160 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.shr d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (88 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiT d10.head hcond (Examples.VyperImmutable.CreationBytecode.jumpdest_code tail (t := 88) rfl rfl)
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem immutableCreation_block_9_taken_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m17 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm17 : Holds (memoryWrite (grow mem [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (Examples.VyperImmutable.immutableCreationBytecode ++ tail) 235 32).toArray⟩) 0 (wordBytes m17))
    (hcond : (bitwiseShr (160 : U256) m17) ≠ 0)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 9 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 88 (immutableCreation_block_9_taken_stack (R := R) (m17 := m17)) (immutableCreation_block_9_taken_memory (tail := tail) (mem := mem)) rdata st C' := by
  exact RD.pack (immutableCreation_block_9_taken hF hstack hm17 hcond h)

/-- Final stack for bytecode block summary `immutableCreation_block_9_fallthrough`. -/
abbrev immutableCreation_block_9_fallthrough_stack {R : List U256} {m17 : U256} : List U256 :=
  (m17 :: R)

/-- Final memory for bytecode block summary `immutableCreation_block_9_fallthrough`. -/
abbrev immutableCreation_block_9_fallthrough_memory {tail : ByteArray} {mem : ByteArray} : ByteArray :=
  (memoryWrite (grow mem [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (Examples.VyperImmutable.immutableCreationBytecode ++ tail) 235 32).toArray⟩)

/-- Automatically generated RD summary for bytecode block at pc 9. -/
theorem immutableCreation_block_9_fallthrough (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m17 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm17 : Holds (memoryWrite (grow mem [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (Examples.VyperImmutable.immutableCreationBytecode ++ tail) 235 32).toArray⟩) 0 (wordBytes m17))
    (hcond : (bitwiseShr (160 : U256) m17) = 0)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 9 R mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 26 (immutableCreation_block_9_fallthrough_stack (R := R) (m17 := m17)) (immutableCreation_block_9_fallthrough_memory (tail := tail) (mem := mem)) rdata st (C + (38 + 3 * wordCount (32 : U256).toNat + growCost mem [((0 : U256), (32 : U256))])) := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.CreationBytecode.decodes_code tail hF (t := 0) rfl).drop 6 9 rfl
  have r1 := r0.push1 (32 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push2 (235 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genCodecopy r3 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.mloadHolds d5.head hm17
  have d6 := d5.next 1 rfl
  have r7 := r6.dup1 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (160 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.shr d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (88 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiNT d10.head hcond
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem immutableCreation_block_9_fallthrough_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m17 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm17 : Holds (memoryWrite (grow mem [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (Examples.VyperImmutable.immutableCreationBytecode ++ tail) 235 32).toArray⟩) 0 (wordBytes m17))
    (hcond : (bitwiseShr (160 : U256) m17) = 0)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 9 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 26 (immutableCreation_block_9_fallthrough_stack (R := R) (m17 := m17)) (immutableCreation_block_9_fallthrough_memory (tail := tail) (mem := mem)) rdata st C' := by
  exact RD.pack (immutableCreation_block_9_fallthrough hF hstack hm17 hcond h)

/-- Final stack for bytecode block summary `immutableCreation_block_26_taken`. -/
abbrev immutableCreation_block_26_taken_stack {R : List U256} {m37 : U256} : List U256 :=
  (m37 :: R)

/-- Final memory for bytecode block summary `immutableCreation_block_26_taken`. -/
abbrev immutableCreation_block_26_taken_memory {tail : ByteArray} {mem : ByteArray} {x0 : U256} : ByteArray :=
  (memoryWrite (grow (writeWord mem (64 : U256) x0) [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (Examples.VyperImmutable.immutableCreationBytecode ++ tail) 299 32).toArray⟩)

/-- Automatically generated RD summary for bytecode block at pc 26. -/
theorem immutableCreation_block_26_taken (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m37 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm37 : Holds (memoryWrite (grow (writeWord mem (64 : U256) x0) [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (Examples.VyperImmutable.immutableCreationBytecode ++ tail) 299 32).toArray⟩) 0 (wordBytes m37))
    (hcond : (bitwiseShl (32 : U256) m37) ≠ 0)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 26 (x0 :: R) mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 88 (immutableCreation_block_26_taken_stack (R := R) (m37 := m37)) (immutableCreation_block_26_taken_memory (tail := tail) (mem := mem) (x0 := x0)) rdata st (C + (44 + growCost mem [((64 : U256), 32)] + 3 * wordCount (32 : U256).toNat + growCost (writeWord mem (64 : U256) x0) [((0 : U256), (32 : U256))])) := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.CreationBytecode.decodes_code tail hF (t := 0) rfl).drop 17 26 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mstoreW d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (32 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push2 (299 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push0 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genCodecopy r5 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.mloadHolds d7.head hm37
  have d8 := d7.next 1 rfl
  have r9 := r8.dup1 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (32 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.shl d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (88 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.jumpiT d12.head hcond (Examples.VyperImmutable.CreationBytecode.jumpdest_code tail (t := 88) rfl rfl)
  exact RD.normalizeCounters r13 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem immutableCreation_block_26_taken_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m37 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm37 : Holds (memoryWrite (grow (writeWord mem (64 : U256) x0) [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (Examples.VyperImmutable.immutableCreationBytecode ++ tail) 299 32).toArray⟩) 0 (wordBytes m37))
    (hcond : (bitwiseShl (32 : U256) m37) ≠ 0)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 26 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 88 (immutableCreation_block_26_taken_stack (R := R) (m37 := m37)) (immutableCreation_block_26_taken_memory (tail := tail) (mem := mem) (x0 := x0)) rdata st C' := by
  exact RD.pack (immutableCreation_block_26_taken hF hstack hm37 hcond h)

/-- Final stack for bytecode block summary `immutableCreation_block_26_fallthrough`. -/
abbrev immutableCreation_block_26_fallthrough_stack {R : List U256} {m37 : U256} : List U256 :=
  (m37 :: R)

/-- Final memory for bytecode block summary `immutableCreation_block_26_fallthrough`. -/
abbrev immutableCreation_block_26_fallthrough_memory {tail : ByteArray} {mem : ByteArray} {x0 : U256} : ByteArray :=
  (memoryWrite (grow (writeWord mem (64 : U256) x0) [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (Examples.VyperImmutable.immutableCreationBytecode ++ tail) 299 32).toArray⟩)

/-- Automatically generated RD summary for bytecode block at pc 26. -/
theorem immutableCreation_block_26_fallthrough (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m37 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm37 : Holds (memoryWrite (grow (writeWord mem (64 : U256) x0) [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (Examples.VyperImmutable.immutableCreationBytecode ++ tail) 299 32).toArray⟩) 0 (wordBytes m37))
    (hcond : (bitwiseShl (32 : U256) m37) = 0)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 26 (x0 :: R) mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 46 (immutableCreation_block_26_fallthrough_stack (R := R) (m37 := m37)) (immutableCreation_block_26_fallthrough_memory (tail := tail) (mem := mem) (x0 := x0)) rdata st (C + (44 + growCost mem [((64 : U256), 32)] + 3 * wordCount (32 : U256).toNat + growCost (writeWord mem (64 : U256) x0) [((0 : U256), (32 : U256))])) := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.CreationBytecode.decodes_code tail hF (t := 0) rfl).drop 17 26 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mstoreW d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (32 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push2 (299 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push0 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genCodecopy r5 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.mloadHolds d7.head hm37
  have d8 := d7.next 1 rfl
  have r9 := r8.dup1 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (32 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.shl d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (88 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.jumpiNT d12.head hcond
  exact RD.normalizeCounters r13 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem immutableCreation_block_26_fallthrough_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m37 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm37 : Holds (memoryWrite (grow (writeWord mem (64 : U256) x0) [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (Examples.VyperImmutable.immutableCreationBytecode ++ tail) 299 32).toArray⟩) 0 (wordBytes m37))
    (hcond : (bitwiseShl (32 : U256) m37) = 0)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 26 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 46 (immutableCreation_block_26_fallthrough_stack (R := R) (m37 := m37)) (immutableCreation_block_26_fallthrough_memory (tail := tail) (mem := mem) (x0 := x0)) rdata st C' := by
  exact RD.pack (immutableCreation_block_26_fallthrough hF hstack hm37 hcond h)

/-- Automatically generated RD summary for bytecode block at pc 46. -/
theorem immutableCreation_block_46 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m51 m63 m69 : U256} {out : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hm51 : Holds (writeWord mem (96 : U256) x0) 64 (wordBytes m51))
    (hm63 : Holds (memoryWrite (grow (writeWord (writeWord mem (96 : U256) x0) (143 : U256) m51) [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (Examples.VyperImmutable.immutableCreationBytecode ++ tail) 267 32).toArray⟩) 0 (wordBytes m63))
    (hm69 : Holds (writeWord (memoryWrite (grow (writeWord (writeWord mem (96 : U256) x0) (143 : U256) m51) [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (Examples.VyperImmutable.immutableCreationBytecode ++ tail) 267 32).toArray⟩) (175 : U256) m63) 96 (wordBytes m69))
    (hret : Holds (memoryWrite (grow (writeWord (writeWord (memoryWrite (grow (writeWord (writeWord mem (96 : U256) x0) (143 : U256) m51) [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (Examples.VyperImmutable.immutableCreationBytecode ++ tail) 267 32).toArray⟩) (175 : U256) m63) (207 : U256) m69) [((0 : U256), (143 : U256))]) 0 ⟨(bufferRead (Examples.VyperImmutable.immutableCreationBytecode ++ tail) 92 143).toArray⟩) 0 out)
    (hretsize : out.size = 239)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 46 (x0 :: R) mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.CreationBytecode.decodes_code tail hF (t := 0) rfl).drop 30 46 rfl
  have r1 := r0.push1 (96 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mstoreW d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (64 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.mloadHolds d3.head hm51
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (143 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.mstoreW d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (32 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push2 (267 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.push0 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genCodecopy r9 d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push0 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.mloadHolds d11.head hm63
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (175 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.mstoreW d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (96 : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.mloadHolds d15.head hm69
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (207 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.mstoreW d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.push2 (143 : U256) d18.head d18.data (by rd_ov)
  have d19 := d18.next 3 rfl
  have r20 := r19.push2 (92 : U256) d19.head d19.data (by rd_ov)
  have d20 := d19.next 3 rfl
  have r21 := r20.push1 (0 : U256) d20.head d20.data (by rd_ov)
  have d21 := d20.next 2 rfl
  have r22 := RD.genCodecopy r21 d21.head
  have d22 := d21.next 1 rfl
  have r23 := r22.push2 (239 : U256) d22.head d22.data (by rd_ov)
  have d23 := d22.next 3 rfl
  have r24 := r23.push1 (0 : U256) d23.head d23.data (by rd_ov)
  have d24 := d23.next 2 rfl
  exact r24.retHolds d24.head hret hretsize

/-- Automatically generated RD summary for bytecode block at pc 88. -/
theorem immutableCreation_block_88 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 88 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.VyperImmutable.CreationBytecode.decodes_code tail hF (t := 88) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head

/-- Final stack for bytecode block summary `immutableCreation_block_92`. -/
abbrev immutableCreation_block_92_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((bitwiseShr (224 : U256) (loadWord msg.data 0 32)) :: R)

/-- Final memory for bytecode block summary `immutableCreation_block_92`. -/
abbrev immutableCreation_block_92_memory {tail : ByteArray} {msg : Message fork} {mem : ByteArray} : ByteArray :=
  (memoryWrite (grow mem [((30 : U256), (2 : U256))]) 30 ⟨(bufferRead (Examples.VyperImmutable.immutableCreationBytecode ++ tail) ((135 : U256) + (bitwiseShl (1 : U256) (bitwiseAnd (bitwiseShr (224 : U256) (loadWord msg.data 0 32)) (3 : U256)))).toNat 2).toArray⟩)

/-- Automatically generated RD summary for bytecode block at pc 92. -/
theorem immutableCreation_block_92 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m114 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm114 : Holds (memoryWrite (grow mem [((30 : U256), (2 : U256))]) 30 ⟨(bufferRead (Examples.VyperImmutable.immutableCreationBytecode ++ tail) ((135 : U256) + (bitwiseShl (1 : U256) (bitwiseAnd (bitwiseShr (224 : U256) (loadWord msg.data 0 32)) (3 : U256)))).toNat 2).toArray⟩) 0 (wordBytes m114))
    (hvalid : isValidJumpDest (validJumpDestinations (Examples.VyperImmutable.immutableCreationBytecode ++ tail)) m114.toNat = true)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 92 R mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 m114.toNat (immutableCreation_block_92_stack (msg := msg) (R := R)) (immutableCreation_block_92_memory (tail := tail) (msg := msg) (mem := mem)) rdata st (C + (54 + 3 * wordCount (2 : U256).toNat + growCost mem [((30 : U256), (2 : U256))])) := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.CreationBytecode.decodes_code tail hF (t := 88) rfl).drop 4 92 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.calldataload d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (224 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shr d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (2 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (3 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup3 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.and d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (1 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.shl d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (135 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.add d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (30 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := RD.genCodecopy r13 d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.push0 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.mloadHolds d15.head hm114
  have d16 := d15.next 1 rfl
  have r17 := r16.jump d16.head hvalid
  exact RD.normalizeCounters r17 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem immutableCreation_block_92_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m114 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm114 : Holds (memoryWrite (grow mem [((30 : U256), (2 : U256))]) 30 ⟨(bufferRead (Examples.VyperImmutable.immutableCreationBytecode ++ tail) ((135 : U256) + (bitwiseShl (1 : U256) (bitwiseAnd (bitwiseShr (224 : U256) (loadWord msg.data 0 32)) (3 : U256)))).toNat 2).toArray⟩) 0 (wordBytes m114))
    (hvalid : isValidJumpDest (validJumpDestinations (Examples.VyperImmutable.immutableCreationBytecode ++ tail)) m114.toNat = true)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 92 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 m114.toNat (immutableCreation_block_92_stack (msg := msg) (R := R)) (immutableCreation_block_92_memory (tail := tail) (msg := msg) (mem := mem)) rdata st C' := by
  exact RD.pack (immutableCreation_block_92 hF hstack hm114 hvalid h)

/-- Automatically generated RD summary for bytecode block at pc 116. -/
theorem immutableCreation_block_116_taken (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (1474176676 : U256)) ≠ 0)
    (hvalid : isValidJumpDest (validJumpDestinations (Examples.VyperImmutable.immutableCreationBytecode ++ tail)) 127 = true)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 116 (x0 :: R) mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 127 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.VyperImmutable.CreationBytecode.decodes_code tail hF (t := 116) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (1474176676 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (127 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond hvalid
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem immutableCreation_block_116_taken_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (1474176676 : U256)) ≠ 0)
    (hvalid : isValidJumpDest (validJumpDestinations (Examples.VyperImmutable.immutableCreationBytecode ++ tail)) 127 = true)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 116 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 127 (x0 :: R) mem rdata st C' := by
  exact RD.pack (immutableCreation_block_116_taken hF hstack hcond hvalid h)

/-- Automatically generated RD summary for bytecode block at pc 116. -/
theorem immutableCreation_block_116_fallthrough (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (1474176676 : U256)) = 0)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 116 (x0 :: R) mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 128 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.VyperImmutable.CreationBytecode.decodes_code tail hF (t := 116) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (1474176676 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (127 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem immutableCreation_block_116_fallthrough_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (1474176676 : U256)) = 0)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 116 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 128 (x0 :: R) mem rdata st C' := by
  exact RD.pack (immutableCreation_block_116_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 128. -/
theorem immutableCreation_block_128_taken (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : msg.value ≠ 0)
    (hvalid : isValidJumpDest (validJumpDestinations (Examples.VyperImmutable.immutableCreationBytecode ++ tail)) 131 = true)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 128 R mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 131 R mem rdata st (C + (15)) := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.CreationBytecode.decodes_code tail hF (t := 116) rfl).drop 6 128 rfl
  have r1 := r0.callvalue d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (131 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond hvalid
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem immutableCreation_block_128_taken_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : msg.value ≠ 0)
    (hvalid : isValidJumpDest (validJumpDestinations (Examples.VyperImmutable.immutableCreationBytecode ++ tail)) 131 = true)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 128 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 131 R mem rdata st C' := by
  exact RD.pack (immutableCreation_block_128_taken hF hstack hcond hvalid h)

/-- Automatically generated RD summary for bytecode block at pc 128. -/
theorem immutableCreation_block_128_fallthrough (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : msg.value = 0)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 128 R mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 133 R mem rdata st (C + (15)) := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.CreationBytecode.decodes_code tail hF (t := 116) rfl).drop 6 128 rfl
  have r1 := r0.callvalue d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (131 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem immutableCreation_block_128_fallthrough_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : msg.value = 0)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 128 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 133 R mem rdata st C' := by
  exact RD.pack (immutableCreation_block_128_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 133. -/
theorem immutableCreation_block_133 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {out : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hret : Holds (memoryWrite (grow mem [((64 : U256), (96 : U256))]) 64 ⟨(bufferRead (Examples.VyperImmutable.immutableCreationBytecode ++ tail) 143 96).toArray⟩) 64 out)
    (hretsize : out.size = 96)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 133 R mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.CreationBytecode.decodes_code tail hF (t := 116) rfl).drop 9 133 rfl
  have r1 := r0.push1 (96 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push2 (143 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push1 (64 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genCodecopy r3 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (96 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (64 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  exact r6.retHolds d6.head hret hretsize

/-- Automatically generated RD summary for bytecode block at pc 146. -/
theorem immutableCreation_block_146_taken (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (2376452955 : U256)) ≠ 0)
    (hvalid : isValidJumpDest (validJumpDestinations (Examples.VyperImmutable.immutableCreationBytecode ++ tail)) 127 = true)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 146 (x0 :: R) mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 127 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.VyperImmutable.CreationBytecode.decodes_code tail hF (t := 146) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (2376452955 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (127 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond hvalid
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem immutableCreation_block_146_taken_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (2376452955 : U256)) ≠ 0)
    (hvalid : isValidJumpDest (validJumpDestinations (Examples.VyperImmutable.immutableCreationBytecode ++ tail)) 127 = true)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 146 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 127 (x0 :: R) mem rdata st C' := by
  exact RD.pack (immutableCreation_block_146_taken hF hstack hcond hvalid h)

/-- Automatically generated RD summary for bytecode block at pc 146. -/
theorem immutableCreation_block_146_fallthrough (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (2376452955 : U256)) = 0)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 146 (x0 :: R) mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 158 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.VyperImmutable.CreationBytecode.decodes_code tail hF (t := 146) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (2376452955 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (127 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem immutableCreation_block_146_fallthrough_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (2376452955 : U256)) = 0)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 146 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 158 (x0 :: R) mem rdata st C' := by
  exact RD.pack (immutableCreation_block_146_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 158. -/
theorem immutableCreation_block_158_taken (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : msg.value ≠ 0)
    (hvalid : isValidJumpDest (validJumpDestinations (Examples.VyperImmutable.immutableCreationBytecode ++ tail)) 131 = true)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 158 R mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 131 R mem rdata st (C + (15)) := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.CreationBytecode.decodes_code tail hF (t := 146) rfl).drop 6 158 rfl
  have r1 := r0.callvalue d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (131 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond hvalid
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem immutableCreation_block_158_taken_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : msg.value ≠ 0)
    (hvalid : isValidJumpDest (validJumpDestinations (Examples.VyperImmutable.immutableCreationBytecode ++ tail)) 131 = true)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 158 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 131 R mem rdata st C' := by
  exact RD.pack (immutableCreation_block_158_taken hF hstack hcond hvalid h)

/-- Automatically generated RD summary for bytecode block at pc 158. -/
theorem immutableCreation_block_158_fallthrough (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : msg.value = 0)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 158 R mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 163 R mem rdata st (C + (15)) := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.CreationBytecode.decodes_code tail hF (t := 146) rfl).drop 6 158 rfl
  have r1 := r0.callvalue d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (131 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem immutableCreation_block_158_fallthrough_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : msg.value = 0)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 158 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 163 R mem rdata st C' := by
  exact RD.pack (immutableCreation_block_158_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 163. -/
theorem immutableCreation_block_163 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {out : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hret : Holds (memoryWrite (grow mem [((64 : U256), (32 : U256))]) 64 ⟨(bufferRead (Examples.VyperImmutable.immutableCreationBytecode ++ tail) 143 32).toArray⟩) 64 out)
    (hretsize : out.size = 32)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 163 R mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.CreationBytecode.decodes_code tail hF (t := 146) rfl).drop 9 163 rfl
  have r1 := r0.push1 (32 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push2 (143 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push1 (64 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genCodecopy r3 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (32 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (64 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  exact r6.retHolds d6.head hret hretsize

/-- Automatically generated RD summary for bytecode block at pc 176. -/
theorem immutableCreation_block_176_taken (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (1597203657 : U256)) ≠ 0)
    (hvalid : isValidJumpDest (validJumpDestinations (Examples.VyperImmutable.immutableCreationBytecode ++ tail)) 127 = true)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 176 (x0 :: R) mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 127 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.VyperImmutable.CreationBytecode.decodes_code tail hF (t := 176) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (1597203657 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (127 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond hvalid
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem immutableCreation_block_176_taken_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (1597203657 : U256)) ≠ 0)
    (hvalid : isValidJumpDest (validJumpDestinations (Examples.VyperImmutable.immutableCreationBytecode ++ tail)) 127 = true)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 176 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 127 (x0 :: R) mem rdata st C' := by
  exact RD.pack (immutableCreation_block_176_taken hF hstack hcond hvalid h)

/-- Automatically generated RD summary for bytecode block at pc 176. -/
theorem immutableCreation_block_176_fallthrough (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (1597203657 : U256)) = 0)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 176 (x0 :: R) mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 188 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.VyperImmutable.CreationBytecode.decodes_code tail hF (t := 176) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (1597203657 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (127 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem immutableCreation_block_176_fallthrough_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (1597203657 : U256)) = 0)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 176 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 188 (x0 :: R) mem rdata st C' := by
  exact RD.pack (immutableCreation_block_176_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 188. -/
theorem immutableCreation_block_188_taken (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (36 : U256))) ≠ 0)
    (hvalid : isValidJumpDest (validJumpDestinations (Examples.VyperImmutable.immutableCreationBytecode ++ tail)) 131 = true)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 188 R mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 131 R mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.CreationBytecode.decodes_code tail hF (t := 176) rfl).drop 6 188 rfl
  have r1 := r0.push1 (36 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldatasize d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.lt d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.or d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (131 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond hvalid
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem immutableCreation_block_188_taken_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (36 : U256))) ≠ 0)
    (hvalid : isValidJumpDest (validJumpDestinations (Examples.VyperImmutable.immutableCreationBytecode ++ tail)) 131 = true)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 188 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 131 R mem rdata st C' := by
  exact RD.pack (immutableCreation_block_188_taken hF hstack hcond hvalid h)

/-- Automatically generated RD summary for bytecode block at pc 188. -/
theorem immutableCreation_block_188_fallthrough (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (36 : U256))) = 0)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 188 R mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 198 R mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.CreationBytecode.decodes_code tail hF (t := 176) rfl).drop 6 188 rfl
  have r1 := r0.push1 (36 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldatasize d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.lt d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.or d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (131 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem immutableCreation_block_188_fallthrough_packed (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (36 : U256))) = 0)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 188 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 198 R mem rdata st C' := by
  exact RD.pack (immutableCreation_block_188_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 198. -/
theorem immutableCreation_block_198 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m206 : U256} {out : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hm206 : Holds (memoryWrite (grow mem [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (Examples.VyperImmutable.immutableCreationBytecode ++ tail) 175 32).toArray⟩) 0 (wordBytes m206))
    (hret : Holds (writeWord (memoryWrite (grow mem [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (Examples.VyperImmutable.immutableCreationBytecode ++ tail) 175 32).toArray⟩) (64 : U256) (equal (loadWord msg.data 4 32) m206)) 64 out)
    (hretsize : out.size = 32)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 198 R mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.CreationBytecode.decodes_code tail hF (t := 176) rfl).drop 13 198 rfl
  have r1 := r0.push1 (32 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push2 (175 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genCodecopy r3 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.mloadHolds d5.head hm206
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (4 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.calldataload d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.eq d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (64 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.mstoreW d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (32 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.push1 (64 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  exact r13.retHolds d13.head hret hretsize

/-- Automatically generated RD summary for bytecode block at pc 219. -/
theorem immutableCreation_block_219 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 219 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.VyperImmutable.CreationBytecode.decodes_code tail hF (t := 219) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head

/-- Automatically generated RD summary for bytecode block at pc 223. -/
theorem immutableCreation_block_223 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 223 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.CreationBytecode.decodes_last tail hF).drop 0 223 rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head

/-- Automatically generated RD summary for bytecode block at pc 227. -/
theorem immutableCreation_block_227 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 227 R mem rdata st C)
    : RDret fork msg e0 st .empty := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.CreationBytecode.decodes_last tail hF).drop 4 227 rfl
  exact r0.stop d0.head

/-- Automatically generated RD summary for bytecode block at pc 228. -/
theorem immutableCreation_block_228 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 228 (x0 :: x1 :: R) mem rdata st C)
    : RDret fork msg e0 st .empty := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.CreationBytecode.decodes_last tail hF).drop 5 228 rfl
  have r1 := r0.xor d0.head
  have d1 := d0.next 1 rfl
  exact r1.stop d1.head

/-- Automatically generated RD summary for bytecode block at pc 230. -/
theorem immutableCreation_block_230 (hF : Fork.dencun ≤ fork) {tail : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (Examples.VyperImmutable.immutableCreationBytecode ++ tail) msg g e0 230 (x0 :: R) mem rdata st C)
    : RDret fork msg e0 st .empty := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.CreationBytecode.decodes_last tail hF).drop 7 230 rfl
  obtain ⟨C1, hC1, r1⟩ := r0.sload d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  exact r1.stop d1.head

/- Unsupported instruction boundary at pc 232: push32 (0x7f). No RD transition is asserted. -/

end immutableCreationBlocks
