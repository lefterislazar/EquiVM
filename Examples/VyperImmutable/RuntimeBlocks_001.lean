import Reasoning.Reach
import Reasoning.Memory
import Reasoning.JumpDest
import Examples.VyperImmutable.Bytecode

namespace immutableBlocks

open EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `immutable_block_0`. -/
abbrev immutable_block_0_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((bitwiseShr (224 : U256) (loadWord msg.data 0 32)) :: R)

/-- Final memory for bytecode block summary `immutable_block_0`. -/
abbrev immutable_block_0_memory {suffix : ByteArray} {msg : Message fork} {mem : ByteArray} : ByteArray :=
  (memoryWrite (grow mem [((30 : U256), (2 : U256))]) 30 ⟨(bufferRead (Examples.VyperImmutable.immutableBytecode ++ suffix) ((135 : U256) + (bitwiseShl (1 : U256) (bitwiseAnd (bitwiseShr (224 : U256) (loadWord msg.data 0 32)) (3 : U256)))).toNat 2).toArray⟩)

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem immutable_block_0 (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m22 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm22 : Holds (memoryWrite (grow mem [((30 : U256), (2 : U256))]) 30 ⟨(bufferRead (Examples.VyperImmutable.immutableBytecode ++ suffix) ((135 : U256) + (bitwiseShl (1 : U256) (bitwiseAnd (bitwiseShr (224 : U256) (loadWord msg.data 0 32)) (3 : U256)))).toNat 2).toArray⟩) 0 (wordBytes m22))
    (hvalid : isValidJumpDest (validJumpDestinations (Examples.VyperImmutable.immutableBytecode ++ suffix)) m22.toNat = true)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 0 R mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 m22.toNat (immutable_block_0_stack (msg := msg) (R := R)) (immutable_block_0_memory (suffix := suffix) (msg := msg) (mem := mem)) rdata st (C + (54 + 3 * wordCount (2 : U256).toNat + growCost mem [((30 : U256), (2 : U256))])) := by
  have r0 := h
  have d0 := Examples.VyperImmutable.Bytecode.decodes_code suffix hF (t := 0) rfl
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
  have r16 := r15.mloadHolds d15.head hm22
  have d16 := d15.next 1 rfl
  have r17 := r16.jump d16.head hvalid
  exact RD.normalizeCounters r17 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem immutable_block_0_packed (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m22 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm22 : Holds (memoryWrite (grow mem [((30 : U256), (2 : U256))]) 30 ⟨(bufferRead (Examples.VyperImmutable.immutableBytecode ++ suffix) ((135 : U256) + (bitwiseShl (1 : U256) (bitwiseAnd (bitwiseShr (224 : U256) (loadWord msg.data 0 32)) (3 : U256)))).toNat 2).toArray⟩) 0 (wordBytes m22))
    (hvalid : isValidJumpDest (validJumpDestinations (Examples.VyperImmutable.immutableBytecode ++ suffix)) m22.toNat = true)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 m22.toNat (immutable_block_0_stack (msg := msg) (R := R)) (immutable_block_0_memory (suffix := suffix) (msg := msg) (mem := mem)) rdata st C' := by
  exact RD.pack (immutable_block_0 hF hstack hm22 hvalid h)

/-- Automatically generated RD summary for bytecode block at pc 24. -/
theorem immutable_block_24_taken (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (1474176676 : U256)) ≠ 0)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 24 (x0 :: R) mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 127 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.VyperImmutable.Bytecode.decodes_code suffix hF (t := 24) rfl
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
  have r6 := r5.jumpiT d5.head hcond (Examples.VyperImmutable.Bytecode.jumpdest_code suffix (t := 127) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem immutable_block_24_taken_packed (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (1474176676 : U256)) ≠ 0)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 24 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 127 (x0 :: R) mem rdata st C' := by
  exact RD.pack (immutable_block_24_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 24. -/
theorem immutable_block_24_fallthrough (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (1474176676 : U256)) = 0)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 24 (x0 :: R) mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 36 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.VyperImmutable.Bytecode.decodes_code suffix hF (t := 24) rfl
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
theorem immutable_block_24_fallthrough_packed (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (1474176676 : U256)) = 0)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 24 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 36 (x0 :: R) mem rdata st C' := by
  exact RD.pack (immutable_block_24_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 36. -/
theorem immutable_block_36_taken (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : msg.value ≠ 0)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 36 R mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 131 R mem rdata st (C + (15)) := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.Bytecode.decodes_code suffix hF (t := 24) rfl).drop 6 36 rfl
  have r1 := r0.callvalue d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (131 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (Examples.VyperImmutable.Bytecode.jumpdest_code suffix (t := 131) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem immutable_block_36_taken_packed (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : msg.value ≠ 0)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 36 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 131 R mem rdata st C' := by
  exact RD.pack (immutable_block_36_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 36. -/
theorem immutable_block_36_fallthrough (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : msg.value = 0)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 36 R mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 41 R mem rdata st (C + (15)) := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.Bytecode.decodes_code suffix hF (t := 24) rfl).drop 6 36 rfl
  have r1 := r0.callvalue d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (131 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem immutable_block_36_fallthrough_packed (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : msg.value = 0)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 36 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 41 R mem rdata st C' := by
  exact RD.pack (immutable_block_36_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 41. -/
theorem immutable_block_41 (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {out : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hret : Holds (memoryWrite (grow mem [((64 : U256), (96 : U256))]) 64 ⟨(bufferRead (Examples.VyperImmutable.immutableBytecode ++ suffix) 143 96).toArray⟩) 64 out)
    (hretsize : out.size = 96)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 41 R mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.Bytecode.decodes_code suffix hF (t := 24) rfl).drop 9 41 rfl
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

/-- Automatically generated RD summary for bytecode block at pc 54. -/
theorem immutable_block_54_taken (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (2376452955 : U256)) ≠ 0)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 54 (x0 :: R) mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 127 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.VyperImmutable.Bytecode.decodes_code suffix hF (t := 54) rfl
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
  have r6 := r5.jumpiT d5.head hcond (Examples.VyperImmutable.Bytecode.jumpdest_code suffix (t := 127) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem immutable_block_54_taken_packed (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (2376452955 : U256)) ≠ 0)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 54 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 127 (x0 :: R) mem rdata st C' := by
  exact RD.pack (immutable_block_54_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 54. -/
theorem immutable_block_54_fallthrough (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (2376452955 : U256)) = 0)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 54 (x0 :: R) mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 66 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.VyperImmutable.Bytecode.decodes_code suffix hF (t := 54) rfl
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
theorem immutable_block_54_fallthrough_packed (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (2376452955 : U256)) = 0)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 54 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 66 (x0 :: R) mem rdata st C' := by
  exact RD.pack (immutable_block_54_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 66. -/
theorem immutable_block_66_taken (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : msg.value ≠ 0)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 66 R mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 131 R mem rdata st (C + (15)) := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.Bytecode.decodes_code suffix hF (t := 54) rfl).drop 6 66 rfl
  have r1 := r0.callvalue d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (131 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (Examples.VyperImmutable.Bytecode.jumpdest_code suffix (t := 131) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem immutable_block_66_taken_packed (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : msg.value ≠ 0)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 66 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 131 R mem rdata st C' := by
  exact RD.pack (immutable_block_66_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 66. -/
theorem immutable_block_66_fallthrough (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : msg.value = 0)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 66 R mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 71 R mem rdata st (C + (15)) := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.Bytecode.decodes_code suffix hF (t := 54) rfl).drop 6 66 rfl
  have r1 := r0.callvalue d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (131 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem immutable_block_66_fallthrough_packed (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : msg.value = 0)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 66 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 71 R mem rdata st C' := by
  exact RD.pack (immutable_block_66_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 71. -/
theorem immutable_block_71 (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {out : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hret : Holds (memoryWrite (grow mem [((64 : U256), (32 : U256))]) 64 ⟨(bufferRead (Examples.VyperImmutable.immutableBytecode ++ suffix) 143 32).toArray⟩) 64 out)
    (hretsize : out.size = 32)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 71 R mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.Bytecode.decodes_code suffix hF (t := 54) rfl).drop 9 71 rfl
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

/-- Automatically generated RD summary for bytecode block at pc 84. -/
theorem immutable_block_84_taken (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (1597203657 : U256)) ≠ 0)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 84 (x0 :: R) mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 127 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.VyperImmutable.Bytecode.decodes_code suffix hF (t := 84) rfl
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
  have r6 := r5.jumpiT d5.head hcond (Examples.VyperImmutable.Bytecode.jumpdest_code suffix (t := 127) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem immutable_block_84_taken_packed (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (1597203657 : U256)) ≠ 0)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 84 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 127 (x0 :: R) mem rdata st C' := by
  exact RD.pack (immutable_block_84_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 84. -/
theorem immutable_block_84_fallthrough (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (1597203657 : U256)) = 0)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 84 (x0 :: R) mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 96 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.VyperImmutable.Bytecode.decodes_code suffix hF (t := 84) rfl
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
theorem immutable_block_84_fallthrough_packed (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (1597203657 : U256)) = 0)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 84 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 96 (x0 :: R) mem rdata st C' := by
  exact RD.pack (immutable_block_84_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 96. -/
theorem immutable_block_96_taken (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (36 : U256))) ≠ 0)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 96 R mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 131 R mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.Bytecode.decodes_code suffix hF (t := 84) rfl).drop 6 96 rfl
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
  have r7 := r6.jumpiT d6.head hcond (Examples.VyperImmutable.Bytecode.jumpdest_code suffix (t := 131) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem immutable_block_96_taken_packed (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (36 : U256))) ≠ 0)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 96 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 131 R mem rdata st C' := by
  exact RD.pack (immutable_block_96_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 96. -/
theorem immutable_block_96_fallthrough (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (36 : U256))) = 0)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 96 R mem rdata st C)
    : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 106 R mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.Bytecode.decodes_code suffix hF (t := 84) rfl).drop 6 96 rfl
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
theorem immutable_block_96_fallthrough_packed (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (36 : U256))) = 0)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 96 R mem rdata st C)
    : ∃ (C' : Nat), RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 106 R mem rdata st C' := by
  exact RD.pack (immutable_block_96_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 106. -/
theorem immutable_block_106 (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m114 : U256} {out : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hm114 : Holds (memoryWrite (grow mem [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (Examples.VyperImmutable.immutableBytecode ++ suffix) 175 32).toArray⟩) 0 (wordBytes m114))
    (hret : Holds (writeWord (memoryWrite (grow mem [((0 : U256), (32 : U256))]) 0 ⟨(bufferRead (Examples.VyperImmutable.immutableBytecode ++ suffix) 175 32).toArray⟩) (64 : U256) (equal (loadWord msg.data 4 32) m114)) 64 out)
    (hretsize : out.size = 32)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 106 R mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.Bytecode.decodes_code suffix hF (t := 84) rfl).drop 13 106 rfl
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
  have r6 := r5.mloadHolds d5.head hm114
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

/-- Automatically generated RD summary for bytecode block at pc 127. -/
theorem immutable_block_127 (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 127 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.VyperImmutable.Bytecode.decodes_code suffix hF (t := 127) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head

/-- Automatically generated RD summary for bytecode block at pc 131. -/
theorem immutable_block_131 (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 131 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.Bytecode.decodes_last suffix hF).drop 0 131 rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head

/-- Automatically generated RD summary for bytecode block at pc 135. -/
theorem immutable_block_135 (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 135 R mem rdata st C)
    : RDret fork msg e0 st .empty := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.Bytecode.decodes_last suffix hF).drop 4 135 rfl
  exact r0.stop d0.head

/-- Automatically generated RD summary for bytecode block at pc 136. -/
theorem immutable_block_136 (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 136 (x0 :: x1 :: R) mem rdata st C)
    : RDret fork msg e0 st .empty := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.Bytecode.decodes_last suffix hF).drop 5 136 rfl
  have r1 := r0.xor d0.head
  have d1 := d0.next 1 rfl
  exact r1.stop d1.head

/-- Automatically generated RD summary for bytecode block at pc 138. -/
theorem immutable_block_138 (hF : Fork.dencun ≤ fork) {suffix : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (Examples.VyperImmutable.immutableBytecode ++ suffix) msg g e0 138 (x0 :: R) mem rdata st C)
    : RDret fork msg e0 st .empty := by
  have r0 := h
  have d0 := (Examples.VyperImmutable.Bytecode.decodes_last suffix hF).drop 7 138 rfl
  obtain ⟨C1, hC1, r1⟩ := r0.sload d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  exact r1.stop d1.head

/- Unsupported instruction boundary at pc 140: push32 (0x7f). No RD transition is asserted. -/

end immutableBlocks
