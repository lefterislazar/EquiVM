import Reasoning.Reach
import Reasoning.Memory
import Reasoning.JumpDest
import Examples.VyperERC20.Bytecode

namespace Examples.VyperERC20.RuntimeBlocks

open EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `vyperERC20_block_0`. -/
abbrev vyperERC20_block_0_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((bitwiseShr (224 : U256) (loadWord msg.data 0 32)) :: R)

/-- Final memory for bytecode block summary `vyperERC20_block_0`. -/
abbrev vyperERC20_block_0_memory {msg : Message fork} {mem : ByteArray} : ByteArray :=
  (memoryWrite (grow mem [((30 : U256), (2 : U256))]) 30 ⟨(bufferRead vyperERC20Bytecode ((805 : U256) + (bitwiseShl (1 : U256) (mod (bitwiseShr (224 : U256) (loadWord msg.data 0 32)) (7 : U256)))).toNat 2).toArray⟩)

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem vyperERC20_block_0 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m22 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm22 : Holds (memoryWrite (grow mem [((30 : U256), (2 : U256))]) 30 ⟨(bufferRead vyperERC20Bytecode ((805 : U256) + (bitwiseShl (1 : U256) (mod (bitwiseShr (224 : U256) (loadWord msg.data 0 32)) (7 : U256)))).toNat 2).toArray⟩) 0 (wordBytes m22))
    (hvalid : isValidJumpDest (validJumpDestinations vyperERC20Bytecode) m22.toNat = true)
    (h : RD fork vyperERC20Bytecode msg g e0 0 R mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 m22.toNat (vyperERC20_block_0_stack (msg := msg) (R := R)) (vyperERC20_block_0_memory (msg := msg) (mem := mem)) rdata st (C + (56 + 3 * wordCount (2 : U256).toNat + growCost mem [((30 : U256), (2 : U256))])) := by
  have r0 := h
  have d0 := Examples.VyperERC20.Bytecode.decodes_code hF (t := 0) rfl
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
  have r6 := r5.push1 (7 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup3 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.mod d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (1 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.shl d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (805 : U256) d10.head d10.data (by rd_ov)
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
theorem vyperERC20_block_0_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m22 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm22 : Holds (memoryWrite (grow mem [((30 : U256), (2 : U256))]) 30 ⟨(bufferRead vyperERC20Bytecode ((805 : U256) + (bitwiseShl (1 : U256) (mod (bitwiseShr (224 : U256) (loadWord msg.data 0 32)) (7 : U256)))).toNat 2).toArray⟩) 0 (wordBytes m22))
    (hvalid : isValidJumpDest (validJumpDestinations vyperERC20Bytecode) m22.toNat = true)
    (h : RD fork vyperERC20Bytecode msg g e0 0 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 m22.toNat (vyperERC20_block_0_stack (msg := msg) (R := R)) (vyperERC20_block_0_memory (msg := msg) (mem := mem)) rdata st C' := by
  exact RD.pack (vyperERC20_block_0 hF hstack hm22 hvalid h)

/-- Automatically generated RD summary for bytecode block at pc 24. -/
theorem vyperERC20_block_24_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (2835717307 : U256)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 24 (x0 :: R) mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 797 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.VyperERC20.Bytecode.decodes_code hF (t := 24) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (2835717307 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (797 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 797) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_24_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (2835717307 : U256)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 24 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 797 (x0 :: R) mem rdata st C' := by
  exact RD.pack (vyperERC20_block_24_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 24. -/
theorem vyperERC20_block_24_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (2835717307 : U256)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 24 (x0 :: R) mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 36 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.VyperERC20.Bytecode.decodes_code hF (t := 24) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (2835717307 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (797 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_24_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (2835717307 : U256)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 24 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 36 (x0 :: R) mem rdata st C' := by
  exact RD.pack (vyperERC20_block_24_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 36. -/
theorem vyperERC20_block_36_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (68 : U256))) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 36 R mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 801 R mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 24) rfl).drop 6 36 rfl
  have r1 := r0.push1 (68 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldatasize d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.lt d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.or d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (801 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 801) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_36_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (68 : U256))) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 36 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 801 R mem rdata st C' := by
  exact RD.pack (vyperERC20_block_36_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 36. -/
theorem vyperERC20_block_36_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (68 : U256))) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 36 R mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 46 R mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 24) rfl).drop 6 36 rfl
  have r1 := r0.push1 (68 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldatasize d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.lt d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.or d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (801 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_36_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (68 : U256))) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 36 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 46 R mem rdata st C' := by
  exact RD.pack (vyperERC20_block_36_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `vyperERC20_block_46_taken`. -/
abbrev vyperERC20_block_46_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((loadWord msg.data 4 32) :: R)

/-- Automatically generated RD summary for bytecode block at pc 46. -/
theorem vyperERC20_block_46_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseShr (160 : U256) (loadWord msg.data 4 32)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 46 R mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 801 (vyperERC20_block_46_taken_stack (msg := msg) (R := R)) mem rdata st (C + (28)) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 24) rfl).drop 13 46 rfl
  have r1 := r0.push1 (4 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldataload d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (160 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shr d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (801 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 801) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_46_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseShr (160 : U256) (loadWord msg.data 4 32)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 46 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 801 (vyperERC20_block_46_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (vyperERC20_block_46_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `vyperERC20_block_46_fallthrough`. -/
abbrev vyperERC20_block_46_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((loadWord msg.data 4 32) :: R)

/-- Automatically generated RD summary for bytecode block at pc 46. -/
theorem vyperERC20_block_46_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseShr (160 : U256) (loadWord msg.data 4 32)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 46 R mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 57 (vyperERC20_block_46_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (28)) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 24) rfl).drop 13 46 rfl
  have r1 := r0.push1 (4 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldataload d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (160 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shr d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (801 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_46_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseShr (160 : U256) (loadWord msg.data 4 32)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 46 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 57 (vyperERC20_block_46_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (vyperERC20_block_46_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `vyperERC20_block_57_taken`. -/
abbrev vyperERC20_block_57_taken_stack {R : List U256} : List U256 :=
  R

/-- Final memory for bytecode block summary `vyperERC20_block_57_taken`. -/
abbrev vyperERC20_block_57_taken_memory {msg : Message fork} {mem : ByteArray} {x0 : U256} : ByteArray :=
  (writeWord (writeWord (writeWord mem (64 : U256) x0) (32 : U256) msg.caller.toU256) (0 : U256) (0 : U256))

/-- Automatically generated RD summary for bytecode block at pc 57. -/
theorem vyperERC20_block_57_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {kb73 : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hk73 : Holds (writeWord (writeWord (writeWord mem (64 : U256) x0) (32 : U256) msg.caller.toU256) (0 : U256) (0 : U256)) 0 kb73)
    (hks73 : kb73.size = 64)
    (hcond : (lessThan (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb73))) (loadWord msg.data 36 32)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 57 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork vyperERC20Bytecode msg g e0 801 (vyperERC20_block_57_taken_stack (R := R)) (vyperERC20_block_57_taken_memory (msg := msg) (mem := mem) (x0 := x0)) rdata st C' := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 24) rfl).drop 20 57 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mstoreW d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (36 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.calldataload d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.caller d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (32 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.mstoreW d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push0 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.mstoreW d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (64 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.push0 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.keccakHolds d12.head hk73 hks73 rfl
  have d13 := d12.next 1 rfl
  obtain ⟨C1, hC1, r14⟩ := r13.sload d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.lt d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (801 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jumpiT d16.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 801) rfl rfl)
  exact ⟨_, by omega, r17⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_57_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {kb73 : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hk73 : Holds (writeWord (writeWord (writeWord mem (64 : U256) x0) (32 : U256) msg.caller.toU256) (0 : U256) (0 : U256)) 0 kb73)
    (hks73 : kb73.size = 64)
    (hcond : (lessThan (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb73))) (loadWord msg.data 36 32)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 57 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 801 (vyperERC20_block_57_taken_stack (R := R)) (vyperERC20_block_57_taken_memory (msg := msg) (mem := mem) (x0 := x0)) rdata st C' := by
  obtain ⟨C, -, h⟩ := vyperERC20_block_57_taken hF hstack hk73 hks73 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `vyperERC20_block_57_fallthrough`. -/
abbrev vyperERC20_block_57_fallthrough_stack {R : List U256} : List U256 :=
  R

/-- Final memory for bytecode block summary `vyperERC20_block_57_fallthrough`. -/
abbrev vyperERC20_block_57_fallthrough_memory {msg : Message fork} {mem : ByteArray} {x0 : U256} : ByteArray :=
  (writeWord (writeWord (writeWord mem (64 : U256) x0) (32 : U256) msg.caller.toU256) (0 : U256) (0 : U256))

/-- Automatically generated RD summary for bytecode block at pc 57. -/
theorem vyperERC20_block_57_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {kb73 : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hk73 : Holds (writeWord (writeWord (writeWord mem (64 : U256) x0) (32 : U256) msg.caller.toU256) (0 : U256) (0 : U256)) 0 kb73)
    (hks73 : kb73.size = 64)
    (hcond : (lessThan (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb73))) (loadWord msg.data 36 32)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 57 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork vyperERC20Bytecode msg g e0 80 (vyperERC20_block_57_fallthrough_stack (R := R)) (vyperERC20_block_57_fallthrough_memory (msg := msg) (mem := mem) (x0 := x0)) rdata st C' := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 24) rfl).drop 20 57 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mstoreW d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (36 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.calldataload d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.caller d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (32 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.mstoreW d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push0 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.mstoreW d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (64 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.push0 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.keccakHolds d12.head hk73 hks73 rfl
  have d13 := d12.next 1 rfl
  obtain ⟨C1, hC1, r14⟩ := r13.sload d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.lt d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (801 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jumpiNT d16.head hcond
  exact ⟨_, by omega, r17⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_57_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {kb73 : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hk73 : Holds (writeWord (writeWord (writeWord mem (64 : U256) x0) (32 : U256) msg.caller.toU256) (0 : U256) (0 : U256)) 0 kb73)
    (hks73 : kb73.size = 64)
    (hcond : (lessThan (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb73))) (loadWord msg.data 36 32)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 57 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 80 (vyperERC20_block_57_fallthrough_stack (R := R)) (vyperERC20_block_57_fallthrough_memory (msg := msg) (mem := mem) (x0 := x0)) rdata st C' := by
  obtain ⟨C, -, h⟩ := vyperERC20_block_57_fallthrough hF hstack hk73 hks73 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `vyperERC20_block_80_taken`. -/
abbrev vyperERC20_block_80_taken_stack {msg : Message fork} {st : TransactionState} {R : List U256} {kb90 : ByteArray} : List U256 :=
  (((st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb90))) - (loadWord msg.data 36 32)) :: (loadWord msg.data 36 32) :: (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb90))) :: (keccak kb90) :: R)

/-- Final memory for bytecode block summary `vyperERC20_block_80_taken`. -/
abbrev vyperERC20_block_80_taken_memory {msg : Message fork} {mem : ByteArray} : ByteArray :=
  (writeWord (writeWord mem (32 : U256) msg.caller.toU256) (0 : U256) (0 : U256))

/-- Automatically generated RD summary for bytecode block at pc 80. -/
theorem vyperERC20_block_80_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {kb90 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hk90 : Holds (writeWord (writeWord mem (32 : U256) msg.caller.toU256) (0 : U256) (0 : U256)) 0 kb90)
    (hks90 : kb90.size = 64)
    (hcond : (greaterThan ((st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb90))) - (loadWord msg.data 36 32)) (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb90)))) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 80 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork vyperERC20Bytecode msg g e0 801 (vyperERC20_block_80_taken_stack (msg := msg) (st := st) (R := R) (kb90 := kb90)) (vyperERC20_block_80_taken_memory (msg := msg) (mem := mem)) rdata st C' := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 24) rfl).drop 37 80 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.caller d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (32 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.mstoreW d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.mstoreW d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (64 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push0 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.keccakHolds d8.head hk90 hks90 rfl
  have d9 := d8.next 1 rfl
  have r10 := r9.dup1 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  obtain ⟨C1, hC1, r11⟩ := r10.sload d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (36 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.calldataload d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.dup1 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup3 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.sub d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.dup3 d16.head (by rd_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.dup2 d17.head (by rd_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.gt d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.push2 (801 : U256) d19.head d19.data (by rd_ov)
  have d20 := d19.next 3 rfl
  have r21 := r20.jumpiT d20.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 801) rfl rfl)
  exact ⟨_, by omega, r21⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_80_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {kb90 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hk90 : Holds (writeWord (writeWord mem (32 : U256) msg.caller.toU256) (0 : U256) (0 : U256)) 0 kb90)
    (hks90 : kb90.size = 64)
    (hcond : (greaterThan ((st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb90))) - (loadWord msg.data 36 32)) (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb90)))) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 80 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 801 (vyperERC20_block_80_taken_stack (msg := msg) (st := st) (R := R) (kb90 := kb90)) (vyperERC20_block_80_taken_memory (msg := msg) (mem := mem)) rdata st C' := by
  obtain ⟨C, -, h⟩ := vyperERC20_block_80_taken hF hstack hk90 hks90 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `vyperERC20_block_80_fallthrough`. -/
abbrev vyperERC20_block_80_fallthrough_stack {msg : Message fork} {st : TransactionState} {R : List U256} {kb90 : ByteArray} : List U256 :=
  (((st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb90))) - (loadWord msg.data 36 32)) :: (loadWord msg.data 36 32) :: (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb90))) :: (keccak kb90) :: R)

/-- Final memory for bytecode block summary `vyperERC20_block_80_fallthrough`. -/
abbrev vyperERC20_block_80_fallthrough_memory {msg : Message fork} {mem : ByteArray} : ByteArray :=
  (writeWord (writeWord mem (32 : U256) msg.caller.toU256) (0 : U256) (0 : U256))

/-- Automatically generated RD summary for bytecode block at pc 80. -/
theorem vyperERC20_block_80_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {kb90 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hk90 : Holds (writeWord (writeWord mem (32 : U256) msg.caller.toU256) (0 : U256) (0 : U256)) 0 kb90)
    (hks90 : kb90.size = 64)
    (hcond : (greaterThan ((st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb90))) - (loadWord msg.data 36 32)) (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb90)))) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 80 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork vyperERC20Bytecode msg g e0 106 (vyperERC20_block_80_fallthrough_stack (msg := msg) (st := st) (R := R) (kb90 := kb90)) (vyperERC20_block_80_fallthrough_memory (msg := msg) (mem := mem)) rdata st C' := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 24) rfl).drop 37 80 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.caller d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (32 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.mstoreW d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.mstoreW d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (64 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push0 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.keccakHolds d8.head hk90 hks90 rfl
  have d9 := d8.next 1 rfl
  have r10 := r9.dup1 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  obtain ⟨C1, hC1, r11⟩ := r10.sload d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (36 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.calldataload d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.dup1 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup3 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.sub d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.dup3 d16.head (by rd_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.dup2 d17.head (by rd_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.gt d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.push2 (801 : U256) d19.head d19.data (by rd_ov)
  have d20 := d19.next 3 rfl
  have r21 := r20.jumpiNT d20.head hcond
  exact ⟨_, by omega, r21⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_80_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {kb90 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hk90 : Holds (writeWord (writeWord mem (32 : U256) msg.caller.toU256) (0 : U256) (0 : U256)) 0 kb90)
    (hks90 : kb90.size = 64)
    (hcond : (greaterThan ((st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb90))) - (loadWord msg.data 36 32)) (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb90)))) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 80 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 106 (vyperERC20_block_80_fallthrough_stack (msg := msg) (st := st) (R := R) (kb90 := kb90)) (vyperERC20_block_80_fallthrough_memory (msg := msg) (mem := mem)) rdata st C' := by
  obtain ⟨C, -, h⟩ := vyperERC20_block_80_fallthrough hF hstack hk90 hks90 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `vyperERC20_block_106_taken`. -/
abbrev vyperERC20_block_106_taken_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {x3 : U256} {R : List U256} {kb125 : ByteArray} : List U256 :=
  ((((sstoreState st msg.currentTarget (U256.toBeBytes x3) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb125))) + (loadWord msg.data 36 32)) :: (loadWord msg.data 36 32) :: ((sstoreState st msg.currentTarget (U256.toBeBytes x3) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb125))) :: (keccak kb125) :: R)

/-- Final memory for bytecode block summary `vyperERC20_block_106_taken`. -/
abbrev vyperERC20_block_106_taken_memory {mem : ByteArray} {m116 : U256} : ByteArray :=
  (writeWord (writeWord mem (32 : U256) m116) (0 : U256) (0 : U256))

/-- Automatically generated RD summary for bytecode block at pc 106. -/
theorem vyperERC20_block_106_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256} {m116 : U256} {kb125 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hm116 : Holds mem 64 (wordBytes m116))
    (hk125 : Holds (writeWord (writeWord mem (32 : U256) m116) (0 : U256) (0 : U256)) 0 kb125)
    (hks125 : kb125.size = 64)
    (hcond : (lessThan (((sstoreState st msg.currentTarget (U256.toBeBytes x3) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb125))) + (loadWord msg.data 36 32)) ((sstoreState st msg.currentTarget (U256.toBeBytes x3) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb125)))) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 106 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork vyperERC20Bytecode msg g e0 801 (vyperERC20_block_106_taken_stack (msg := msg) (st := st) (x0 := x0) (x3 := x3) (R := R) (kb125 := kb125)) (vyperERC20_block_106_taken_memory (mem := mem) (m116 := m116)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes x3) x0) C' := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 24) rfl).drop 58 106 rfl
  have r1 := r0.swap1 d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  obtain ⟨C1, hC1, r6⟩ := r5.sstore d5.head hstatic
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push0 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (64 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.mloadHolds d9.head hm116
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (32 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push0 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.mstoreW d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (64 : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.push0 d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.keccakHolds d16.head hk125 hks125 rfl
  have d17 := d16.next 1 rfl
  have r18 := r17.dup1 d17.head (by rd_ov)
  have d18 := d17.next 1 rfl
  obtain ⟨C2, hC2, r19⟩ := r18.sload d18.head (by rd_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push1 (36 : U256) d19.head d19.data (by rd_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.calldataload d20.head
  have d21 := d20.next 1 rfl
  have r22 := r21.dup1 d21.head (by rd_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup3 d22.head (by rd_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.add d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.dup3 d24.head (by rd_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.dup2 d25.head (by rd_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.lt d26.head
  have d27 := d26.next 1 rfl
  have r28 := r27.push2 (801 : U256) d27.head d27.data (by rd_ov)
  have d28 := d27.next 3 rfl
  have r29 := r28.jumpiT d28.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 801) rfl rfl)
  exact ⟨_, by omega, r29⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_106_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256} {m116 : U256} {kb125 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hm116 : Holds mem 64 (wordBytes m116))
    (hk125 : Holds (writeWord (writeWord mem (32 : U256) m116) (0 : U256) (0 : U256)) 0 kb125)
    (hks125 : kb125.size = 64)
    (hcond : (lessThan (((sstoreState st msg.currentTarget (U256.toBeBytes x3) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb125))) + (loadWord msg.data 36 32)) ((sstoreState st msg.currentTarget (U256.toBeBytes x3) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb125)))) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 106 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 801 (vyperERC20_block_106_taken_stack (msg := msg) (st := st) (x0 := x0) (x3 := x3) (R := R) (kb125 := kb125)) (vyperERC20_block_106_taken_memory (mem := mem) (m116 := m116)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes x3) x0) C' := by
  obtain ⟨C, -, h⟩ := vyperERC20_block_106_taken hF hstack hstatic hm116 hk125 hks125 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `vyperERC20_block_106_fallthrough`. -/
abbrev vyperERC20_block_106_fallthrough_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {x3 : U256} {R : List U256} {kb125 : ByteArray} : List U256 :=
  ((((sstoreState st msg.currentTarget (U256.toBeBytes x3) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb125))) + (loadWord msg.data 36 32)) :: (loadWord msg.data 36 32) :: ((sstoreState st msg.currentTarget (U256.toBeBytes x3) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb125))) :: (keccak kb125) :: R)

/-- Final memory for bytecode block summary `vyperERC20_block_106_fallthrough`. -/
abbrev vyperERC20_block_106_fallthrough_memory {mem : ByteArray} {m116 : U256} : ByteArray :=
  (writeWord (writeWord mem (32 : U256) m116) (0 : U256) (0 : U256))

/-- Automatically generated RD summary for bytecode block at pc 106. -/
theorem vyperERC20_block_106_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256} {m116 : U256} {kb125 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hm116 : Holds mem 64 (wordBytes m116))
    (hk125 : Holds (writeWord (writeWord mem (32 : U256) m116) (0 : U256) (0 : U256)) 0 kb125)
    (hks125 : kb125.size = 64)
    (hcond : (lessThan (((sstoreState st msg.currentTarget (U256.toBeBytes x3) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb125))) + (loadWord msg.data 36 32)) ((sstoreState st msg.currentTarget (U256.toBeBytes x3) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb125)))) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 106 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork vyperERC20Bytecode msg g e0 141 (vyperERC20_block_106_fallthrough_stack (msg := msg) (st := st) (x0 := x0) (x3 := x3) (R := R) (kb125 := kb125)) (vyperERC20_block_106_fallthrough_memory (mem := mem) (m116 := m116)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes x3) x0) C' := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 24) rfl).drop 58 106 rfl
  have r1 := r0.swap1 d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  obtain ⟨C1, hC1, r6⟩ := r5.sstore d5.head hstatic
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push0 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (64 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.mloadHolds d9.head hm116
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (32 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push0 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.mstoreW d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (64 : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.push0 d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.keccakHolds d16.head hk125 hks125 rfl
  have d17 := d16.next 1 rfl
  have r18 := r17.dup1 d17.head (by rd_ov)
  have d18 := d17.next 1 rfl
  obtain ⟨C2, hC2, r19⟩ := r18.sload d18.head (by rd_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push1 (36 : U256) d19.head d19.data (by rd_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.calldataload d20.head
  have d21 := d20.next 1 rfl
  have r22 := r21.dup1 d21.head (by rd_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup3 d22.head (by rd_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.add d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.dup3 d24.head (by rd_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.dup2 d25.head (by rd_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.lt d26.head
  have d27 := d26.next 1 rfl
  have r28 := r27.push2 (801 : U256) d27.head d27.data (by rd_ov)
  have d28 := d27.next 3 rfl
  have r29 := r28.jumpiNT d28.head hcond
  exact ⟨_, by omega, r29⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_106_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256} {m116 : U256} {kb125 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hm116 : Holds mem 64 (wordBytes m116))
    (hk125 : Holds (writeWord (writeWord mem (32 : U256) m116) (0 : U256) (0 : U256)) 0 kb125)
    (hks125 : kb125.size = 64)
    (hcond : (lessThan (((sstoreState st msg.currentTarget (U256.toBeBytes x3) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb125))) + (loadWord msg.data 36 32)) ((sstoreState st msg.currentTarget (U256.toBeBytes x3) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb125)))) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 106 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 141 (vyperERC20_block_106_fallthrough_stack (msg := msg) (st := st) (x0 := x0) (x3 := x3) (R := R) (kb125 := kb125)) (vyperERC20_block_106_fallthrough_memory (mem := mem) (m116 := m116)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes x3) x0) C' := by
  obtain ⟨C, -, h⟩ := vyperERC20_block_106_fallthrough hF hstack hstatic hm116 hk125 hks125 hcond h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 141. -/
theorem vyperERC20_block_141 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256} {m150 : U256} {out : ByteArray}
    (hstack : R.length + 5 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hm150 : Holds mem 64 (wordBytes m150))
    (hret : Holds (writeWord (grow (writeWord mem (96 : U256) (loadWord msg.data 36 32)) [((96 : U256), (32 : U256))]) (96 : U256) (1 : U256)) 96 out)
    (hretsize : out.size = 32)
    (h : RD fork vyperERC20Bytecode msg g e0 141 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RDret fork msg e0 (sstoreState st msg.currentTarget (U256.toBeBytes x3) x0) out := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 24) rfl).drop 87 141 rfl
  have r1 := r0.swap1 d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  obtain ⟨C1, hC1, r6⟩ := r5.sstore d5.head hstatic
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (64 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.mloadHolds d8.head hm150
  have d9 := d8.next 1 rfl
  have r10 := r9.caller d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push32 (0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 33 rfl
  have r12 := r11.push1 (36 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.calldataload d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (96 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.mstoreW d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (32 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.push1 (96 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.log3 d17.head hstatic
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (1 : U256) d18.head d18.data (by rd_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.push1 (96 : U256) d19.head d19.data (by rd_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.mstoreW d20.head
  have d21 := d20.next 1 rfl
  have r22 := r21.push1 (32 : U256) d21.head d21.data (by rd_ov)
  have d22 := d21.next 2 rfl
  have r23 := r22.push1 (96 : U256) d22.head d22.data (by rd_ov)
  have d23 := d22.next 2 rfl
  exact r23.retHolds d23.head hret hretsize

/-- Automatically generated RD summary for bytecode block at pc 206. -/
theorem vyperERC20_block_206_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (157198259 : U256)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 206 (x0 :: R) mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 797 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.VyperERC20.Bytecode.decodes_code hF (t := 206) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (157198259 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (797 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 797) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_206_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (157198259 : U256)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 206 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 797 (x0 :: R) mem rdata st C' := by
  exact RD.pack (vyperERC20_block_206_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 206. -/
theorem vyperERC20_block_206_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (157198259 : U256)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 206 (x0 :: R) mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 218 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.VyperERC20.Bytecode.decodes_code hF (t := 206) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (157198259 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (797 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_206_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (157198259 : U256)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 206 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 218 (x0 :: R) mem rdata st C' := by
  exact RD.pack (vyperERC20_block_206_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 218. -/
theorem vyperERC20_block_218_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (68 : U256))) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 218 R mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 801 R mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 206) rfl).drop 6 218 rfl
  have r1 := r0.push1 (68 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldatasize d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.lt d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.or d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (801 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 801) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_218_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (68 : U256))) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 218 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 801 R mem rdata st C' := by
  exact RD.pack (vyperERC20_block_218_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 218. -/
theorem vyperERC20_block_218_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (68 : U256))) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 218 R mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 228 R mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 206) rfl).drop 6 218 rfl
  have r1 := r0.push1 (68 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldatasize d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.lt d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.or d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (801 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_218_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (68 : U256))) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 218 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 228 R mem rdata st C' := by
  exact RD.pack (vyperERC20_block_218_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `vyperERC20_block_228_taken`. -/
abbrev vyperERC20_block_228_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((loadWord msg.data 4 32) :: R)

/-- Automatically generated RD summary for bytecode block at pc 228. -/
theorem vyperERC20_block_228_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseShr (160 : U256) (loadWord msg.data 4 32)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 228 R mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 801 (vyperERC20_block_228_taken_stack (msg := msg) (R := R)) mem rdata st (C + (28)) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 206) rfl).drop 13 228 rfl
  have r1 := r0.push1 (4 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldataload d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (160 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shr d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (801 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 801) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_228_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseShr (160 : U256) (loadWord msg.data 4 32)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 228 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 801 (vyperERC20_block_228_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (vyperERC20_block_228_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `vyperERC20_block_228_fallthrough`. -/
abbrev vyperERC20_block_228_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((loadWord msg.data 4 32) :: R)

/-- Automatically generated RD summary for bytecode block at pc 228. -/
theorem vyperERC20_block_228_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseShr (160 : U256) (loadWord msg.data 4 32)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 228 R mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 239 (vyperERC20_block_228_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (28)) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 206) rfl).drop 13 228 rfl
  have r1 := r0.push1 (4 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldataload d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (160 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shr d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (801 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_228_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseShr (160 : U256) (loadWord msg.data 4 32)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 228 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 239 (vyperERC20_block_228_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (vyperERC20_block_228_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 239. -/
theorem vyperERC20_block_239 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {kb256 : ByteArray} {m260 : U256} {kb269 : ByteArray} {m275 : U256} {out : ByteArray}
    (hstack : R.length + 5 ≤ 1024)
    (hk256 : Holds (writeWord (writeWord (writeWord mem (64 : U256) x0) (32 : U256) msg.caller.toU256) (0 : U256) (1 : U256)) 0 kb256)
    (hks256 : kb256.size = 64)
    (hm260 : Holds (writeWord (writeWord (writeWord mem (64 : U256) x0) (32 : U256) msg.caller.toU256) (0 : U256) (1 : U256)) 64 (wordBytes m260))
    (hk269 : Holds (writeWord (writeWord (writeWord (writeWord (writeWord mem (64 : U256) x0) (32 : U256) msg.caller.toU256) (0 : U256) (1 : U256)) (32 : U256) m260) (0 : U256) (keccak kb256)) 0 kb269)
    (hks269 : kb269.size = 64)
    (hstatic : msg.isStatic = false)
    (hm275 : Holds (writeWord (writeWord (writeWord (writeWord (writeWord mem (64 : U256) x0) (32 : U256) msg.caller.toU256) (0 : U256) (1 : U256)) (32 : U256) m260) (0 : U256) (keccak kb256)) 64 (wordBytes m275))
    (hret : Holds (writeWord (grow (writeWord (writeWord (writeWord (writeWord (writeWord (writeWord mem (64 : U256) x0) (32 : U256) msg.caller.toU256) (0 : U256) (1 : U256)) (32 : U256) m260) (0 : U256) (keccak kb256)) (96 : U256) (loadWord msg.data 36 32)) [((96 : U256), (32 : U256))]) (96 : U256) (1 : U256)) 96 out)
    (hretsize : out.size = 32)
    (h : RD fork vyperERC20Bytecode msg g e0 239 (x0 :: R) mem rdata st C)
    : RDret fork msg e0 (sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb269)) (loadWord msg.data 36 32)) out := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 206) rfl).drop 20 239 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mstoreW d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (36 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.calldataload d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (1 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.caller d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (32 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.mstoreW d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push0 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.mstoreW d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (64 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.push0 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.keccakHolds d12.head hk256 hks256 rfl
  have d13 := d12.next 1 rfl
  have r14 := r13.dup1 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (64 : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.mloadHolds d15.head hm260
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (32 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.mstoreW d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.push0 d18.head (by rd_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.mstoreW d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (64 : U256) d20.head d20.data (by rd_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.push0 d21.head (by rd_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.keccakHolds d22.head hk269 hks269 rfl
  have d23 := d22.next 1 rfl
  have r24 := r23.swap1 d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.pop d24.head
  have d25 := d24.next 1 rfl
  obtain ⟨C1, hC1, r26⟩ := r25.sstore d25.head hstatic
  have d26 := d25.next 1 rfl
  have r27 := r26.push1 (64 : U256) d26.head d26.data (by rd_ov)
  have d27 := d26.next 2 rfl
  have r28 := r27.mloadHolds d27.head hm275
  have d28 := d27.next 1 rfl
  have r29 := r28.caller d28.head (by rd_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.push32 (0x8c5be1e5ebec7d5bd14f71427d1e84f3dd0314c0f7b2291e5b200ac8c7c3b925 : U256) d29.head d29.data (by rd_ov)
  have d30 := d29.next 33 rfl
  have r31 := r30.push1 (36 : U256) d30.head d30.data (by rd_ov)
  have d31 := d30.next 2 rfl
  have r32 := r31.calldataload d31.head
  have d32 := d31.next 1 rfl
  have r33 := r32.push1 (96 : U256) d32.head d32.data (by rd_ov)
  have d33 := d32.next 2 rfl
  have r34 := r33.mstoreW d33.head
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (32 : U256) d34.head d34.data (by rd_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.push1 (96 : U256) d35.head d35.data (by rd_ov)
  have d36 := d35.next 2 rfl
  have r37 := r36.log3 d36.head hstatic
  have d37 := d36.next 1 rfl
  have r38 := r37.push1 (1 : U256) d37.head d37.data (by rd_ov)
  have d38 := d37.next 2 rfl
  have r39 := r38.push1 (96 : U256) d38.head d38.data (by rd_ov)
  have d39 := d38.next 2 rfl
  have r40 := r39.mstoreW d39.head
  have d40 := d39.next 1 rfl
  have r41 := r40.push1 (32 : U256) d40.head d40.data (by rd_ov)
  have d41 := d40.next 2 rfl
  have r42 := r41.push1 (96 : U256) d41.head d41.data (by rd_ov)
  have d42 := d41.next 2 rfl
  exact r42.retHolds d42.head hret hretsize

/-- Automatically generated RD summary for bytecode block at pc 331. -/
theorem vyperERC20_block_331_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (599290589 : U256)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 331 (x0 :: R) mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 797 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.VyperERC20.Bytecode.decodes_code hF (t := 331) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (599290589 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (797 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 797) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_331_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (599290589 : U256)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 331 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 797 (x0 :: R) mem rdata st C' := by
  exact RD.pack (vyperERC20_block_331_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 331. -/
theorem vyperERC20_block_331_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (599290589 : U256)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 331 (x0 :: R) mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 343 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.VyperERC20.Bytecode.decodes_code hF (t := 331) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (599290589 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (797 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_331_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (599290589 : U256)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 331 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 343 (x0 :: R) mem rdata st C' := by
  exact RD.pack (vyperERC20_block_331_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 343. -/
theorem vyperERC20_block_343_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (100 : U256))) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 343 R mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 801 R mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 331) rfl).drop 6 343 rfl
  have r1 := r0.push1 (100 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldatasize d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.lt d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.or d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (801 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 801) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_343_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (100 : U256))) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 343 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 801 R mem rdata st C' := by
  exact RD.pack (vyperERC20_block_343_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 343. -/
theorem vyperERC20_block_343_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (100 : U256))) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 343 R mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 353 R mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 331) rfl).drop 6 343 rfl
  have r1 := r0.push1 (100 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldatasize d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.lt d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.or d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (801 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_343_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (100 : U256))) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 343 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 353 R mem rdata st C' := by
  exact RD.pack (vyperERC20_block_343_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `vyperERC20_block_353_taken`. -/
abbrev vyperERC20_block_353_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((loadWord msg.data 4 32) :: R)

/-- Automatically generated RD summary for bytecode block at pc 353. -/
theorem vyperERC20_block_353_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseShr (160 : U256) (loadWord msg.data 4 32)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 353 R mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 801 (vyperERC20_block_353_taken_stack (msg := msg) (R := R)) mem rdata st (C + (28)) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 331) rfl).drop 13 353 rfl
  have r1 := r0.push1 (4 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldataload d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (160 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shr d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (801 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 801) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_353_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseShr (160 : U256) (loadWord msg.data 4 32)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 353 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 801 (vyperERC20_block_353_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (vyperERC20_block_353_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `vyperERC20_block_353_fallthrough`. -/
abbrev vyperERC20_block_353_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((loadWord msg.data 4 32) :: R)

/-- Automatically generated RD summary for bytecode block at pc 353. -/
theorem vyperERC20_block_353_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseShr (160 : U256) (loadWord msg.data 4 32)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 353 R mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 364 (vyperERC20_block_353_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (28)) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 331) rfl).drop 13 353 rfl
  have r1 := r0.push1 (4 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldataload d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (160 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shr d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (801 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_353_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseShr (160 : U256) (loadWord msg.data 4 32)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 353 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 364 (vyperERC20_block_353_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (vyperERC20_block_353_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `vyperERC20_block_364_taken`. -/
abbrev vyperERC20_block_364_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((loadWord msg.data 36 32) :: R)

/-- Final memory for bytecode block summary `vyperERC20_block_364_taken`. -/
abbrev vyperERC20_block_364_taken_memory {mem : ByteArray} {x0 : U256} : ByteArray :=
  (writeWord mem (64 : U256) x0)

/-- Automatically generated RD summary for bytecode block at pc 364. -/
theorem vyperERC20_block_364_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseShr (160 : U256) (loadWord msg.data 36 32)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 364 (x0 :: R) mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 801 (vyperERC20_block_364_taken_stack (msg := msg) (R := R)) (vyperERC20_block_364_taken_memory (mem := mem) (x0 := x0)) rdata st (C + (34 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 331) rfl).drop 20 364 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mstoreW d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (36 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.calldataload d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (160 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shr d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (801 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 801) rfl rfl)
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_364_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseShr (160 : U256) (loadWord msg.data 36 32)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 364 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 801 (vyperERC20_block_364_taken_stack (msg := msg) (R := R)) (vyperERC20_block_364_taken_memory (mem := mem) (x0 := x0)) rdata st C' := by
  exact RD.pack (vyperERC20_block_364_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `vyperERC20_block_364_fallthrough`. -/
abbrev vyperERC20_block_364_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((loadWord msg.data 36 32) :: R)

/-- Final memory for bytecode block summary `vyperERC20_block_364_fallthrough`. -/
abbrev vyperERC20_block_364_fallthrough_memory {mem : ByteArray} {x0 : U256} : ByteArray :=
  (writeWord mem (64 : U256) x0)

/-- Automatically generated RD summary for bytecode block at pc 364. -/
theorem vyperERC20_block_364_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseShr (160 : U256) (loadWord msg.data 36 32)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 364 (x0 :: R) mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 378 (vyperERC20_block_364_fallthrough_stack (msg := msg) (R := R)) (vyperERC20_block_364_fallthrough_memory (mem := mem) (x0 := x0)) rdata st (C + (34 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 331) rfl).drop 20 364 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mstoreW d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (36 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.calldataload d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (160 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shr d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (801 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_364_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseShr (160 : U256) (loadWord msg.data 36 32)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 364 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 378 (vyperERC20_block_364_fallthrough_stack (msg := msg) (R := R)) (vyperERC20_block_364_fallthrough_memory (mem := mem) (x0 := x0)) rdata st C' := by
  exact RD.pack (vyperERC20_block_364_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `vyperERC20_block_378_taken`. -/
abbrev vyperERC20_block_378_taken_stack {R : List U256} : List U256 :=
  R

/-- Final memory for bytecode block summary `vyperERC20_block_378_taken`. -/
abbrev vyperERC20_block_378_taken_memory {msg : Message fork} {mem : ByteArray} {st : TransactionState} {x0 : U256} {m385 : U256} {kb394 : ByteArray} {kb405 : ByteArray} : ByteArray :=
  (writeWord (writeWord (writeWord (writeWord (writeWord (writeWord mem (96 : U256) x0) (32 : U256) m385) (0 : U256) (1 : U256)) (32 : U256) msg.caller.toU256) (0 : U256) (keccak kb394)) (128 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb405))))

/-- Automatically generated RD summary for bytecode block at pc 378. -/
theorem vyperERC20_block_378_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m385 : U256} {kb394 kb405 : ByteArray} {m417 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm385 : Holds (writeWord mem (96 : U256) x0) 64 (wordBytes m385))
    (hk394 : Holds (writeWord (writeWord (writeWord mem (96 : U256) x0) (32 : U256) m385) (0 : U256) (1 : U256)) 0 kb394)
    (hks394 : kb394.size = 64)
    (hk405 : Holds (writeWord (writeWord (writeWord (writeWord (writeWord mem (96 : U256) x0) (32 : U256) m385) (0 : U256) (1 : U256)) (32 : U256) msg.caller.toU256) (0 : U256) (keccak kb394)) 0 kb405)
    (hks405 : kb405.size = 64)
    (hm417 : Holds (writeWord (writeWord (writeWord (writeWord (writeWord (writeWord mem (96 : U256) x0) (32 : U256) m385) (0 : U256) (1 : U256)) (32 : U256) msg.caller.toU256) (0 : U256) (keccak kb394)) (128 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb405)))) 128 (wordBytes m417))
    (hcond : (lessThan m417 (loadWord msg.data 68 32)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 378 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork vyperERC20Bytecode msg g e0 801 (vyperERC20_block_378_taken_stack (R := R)) (vyperERC20_block_378_taken_memory (msg := msg) (mem := mem) (st := st) (x0 := x0) (m385 := m385) (kb394 := kb394) (kb405 := kb405)) rdata st C' := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 331) rfl).drop 29 378 rfl
  have r1 := r0.push1 (96 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mstoreW d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (1 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (64 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.mloadHolds d4.head hm385
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (32 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push0 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.mstoreW d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (64 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.push0 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.keccakHolds d11.head hk394 hks394 rfl
  have d12 := d11.next 1 rfl
  have r13 := r12.dup1 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.caller d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (32 : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.mstoreW d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.push0 d16.head (by rd_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.mstoreW d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (64 : U256) d18.head d18.data (by rd_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.push0 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.keccakHolds d20.head hk405 hks405 rfl
  have d21 := d20.next 1 rfl
  have r22 := r21.swap1 d21.head
  have d22 := d21.next 1 rfl
  have r23 := r22.pop d22.head
  have d23 := d22.next 1 rfl
  obtain ⟨C1, hC1, r24⟩ := r23.sload d23.head (by rd_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push1 (128 : U256) d24.head d24.data (by rd_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.mstoreW d25.head
  have d26 := d25.next 1 rfl
  have r27 := r26.push1 (68 : U256) d26.head d26.data (by rd_ov)
  have d27 := d26.next 2 rfl
  have r28 := r27.calldataload d27.head
  have d28 := d27.next 1 rfl
  have r29 := r28.push1 (128 : U256) d28.head d28.data (by rd_ov)
  have d29 := d28.next 2 rfl
  have r30 := r29.mloadHolds d29.head hm417
  have d30 := d29.next 1 rfl
  have r31 := r30.lt d30.head
  have d31 := d30.next 1 rfl
  have r32 := r31.push2 (801 : U256) d31.head d31.data (by rd_ov)
  have d32 := d31.next 3 rfl
  have r33 := r32.jumpiT d32.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 801) rfl rfl)
  exact ⟨_, by omega, r33⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_378_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m385 : U256} {kb394 kb405 : ByteArray} {m417 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm385 : Holds (writeWord mem (96 : U256) x0) 64 (wordBytes m385))
    (hk394 : Holds (writeWord (writeWord (writeWord mem (96 : U256) x0) (32 : U256) m385) (0 : U256) (1 : U256)) 0 kb394)
    (hks394 : kb394.size = 64)
    (hk405 : Holds (writeWord (writeWord (writeWord (writeWord (writeWord mem (96 : U256) x0) (32 : U256) m385) (0 : U256) (1 : U256)) (32 : U256) msg.caller.toU256) (0 : U256) (keccak kb394)) 0 kb405)
    (hks405 : kb405.size = 64)
    (hm417 : Holds (writeWord (writeWord (writeWord (writeWord (writeWord (writeWord mem (96 : U256) x0) (32 : U256) m385) (0 : U256) (1 : U256)) (32 : U256) msg.caller.toU256) (0 : U256) (keccak kb394)) (128 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb405)))) 128 (wordBytes m417))
    (hcond : (lessThan m417 (loadWord msg.data 68 32)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 378 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 801 (vyperERC20_block_378_taken_stack (R := R)) (vyperERC20_block_378_taken_memory (msg := msg) (mem := mem) (st := st) (x0 := x0) (m385 := m385) (kb394 := kb394) (kb405 := kb405)) rdata st C' := by
  obtain ⟨C, -, h⟩ := vyperERC20_block_378_taken hF hstack hm385 hk394 hks394 hk405 hks405 hm417 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `vyperERC20_block_378_fallthrough`. -/
abbrev vyperERC20_block_378_fallthrough_stack {R : List U256} : List U256 :=
  R

/-- Final memory for bytecode block summary `vyperERC20_block_378_fallthrough`. -/
abbrev vyperERC20_block_378_fallthrough_memory {msg : Message fork} {mem : ByteArray} {st : TransactionState} {x0 : U256} {m385 : U256} {kb394 : ByteArray} {kb405 : ByteArray} : ByteArray :=
  (writeWord (writeWord (writeWord (writeWord (writeWord (writeWord mem (96 : U256) x0) (32 : U256) m385) (0 : U256) (1 : U256)) (32 : U256) msg.caller.toU256) (0 : U256) (keccak kb394)) (128 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb405))))

/-- Automatically generated RD summary for bytecode block at pc 378. -/
theorem vyperERC20_block_378_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m385 : U256} {kb394 kb405 : ByteArray} {m417 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm385 : Holds (writeWord mem (96 : U256) x0) 64 (wordBytes m385))
    (hk394 : Holds (writeWord (writeWord (writeWord mem (96 : U256) x0) (32 : U256) m385) (0 : U256) (1 : U256)) 0 kb394)
    (hks394 : kb394.size = 64)
    (hk405 : Holds (writeWord (writeWord (writeWord (writeWord (writeWord mem (96 : U256) x0) (32 : U256) m385) (0 : U256) (1 : U256)) (32 : U256) msg.caller.toU256) (0 : U256) (keccak kb394)) 0 kb405)
    (hks405 : kb405.size = 64)
    (hm417 : Holds (writeWord (writeWord (writeWord (writeWord (writeWord (writeWord mem (96 : U256) x0) (32 : U256) m385) (0 : U256) (1 : U256)) (32 : U256) msg.caller.toU256) (0 : U256) (keccak kb394)) (128 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb405)))) 128 (wordBytes m417))
    (hcond : (lessThan m417 (loadWord msg.data 68 32)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 378 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork vyperERC20Bytecode msg g e0 423 (vyperERC20_block_378_fallthrough_stack (R := R)) (vyperERC20_block_378_fallthrough_memory (msg := msg) (mem := mem) (st := st) (x0 := x0) (m385 := m385) (kb394 := kb394) (kb405 := kb405)) rdata st C' := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 331) rfl).drop 29 378 rfl
  have r1 := r0.push1 (96 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mstoreW d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (1 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (64 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.mloadHolds d4.head hm385
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (32 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push0 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.mstoreW d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (64 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.push0 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.keccakHolds d11.head hk394 hks394 rfl
  have d12 := d11.next 1 rfl
  have r13 := r12.dup1 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.caller d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (32 : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.mstoreW d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.push0 d16.head (by rd_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.mstoreW d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (64 : U256) d18.head d18.data (by rd_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.push0 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.keccakHolds d20.head hk405 hks405 rfl
  have d21 := d20.next 1 rfl
  have r22 := r21.swap1 d21.head
  have d22 := d21.next 1 rfl
  have r23 := r22.pop d22.head
  have d23 := d22.next 1 rfl
  obtain ⟨C1, hC1, r24⟩ := r23.sload d23.head (by rd_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push1 (128 : U256) d24.head d24.data (by rd_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.mstoreW d25.head
  have d26 := d25.next 1 rfl
  have r27 := r26.push1 (68 : U256) d26.head d26.data (by rd_ov)
  have d27 := d26.next 2 rfl
  have r28 := r27.calldataload d27.head
  have d28 := d27.next 1 rfl
  have r29 := r28.push1 (128 : U256) d28.head d28.data (by rd_ov)
  have d29 := d28.next 2 rfl
  have r30 := r29.mloadHolds d29.head hm417
  have d30 := d29.next 1 rfl
  have r31 := r30.lt d30.head
  have d31 := d30.next 1 rfl
  have r32 := r31.push2 (801 : U256) d31.head d31.data (by rd_ov)
  have d32 := d31.next 3 rfl
  have r33 := r32.jumpiNT d32.head hcond
  exact ⟨_, by omega, r33⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_378_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m385 : U256} {kb394 kb405 : ByteArray} {m417 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm385 : Holds (writeWord mem (96 : U256) x0) 64 (wordBytes m385))
    (hk394 : Holds (writeWord (writeWord (writeWord mem (96 : U256) x0) (32 : U256) m385) (0 : U256) (1 : U256)) 0 kb394)
    (hks394 : kb394.size = 64)
    (hk405 : Holds (writeWord (writeWord (writeWord (writeWord (writeWord mem (96 : U256) x0) (32 : U256) m385) (0 : U256) (1 : U256)) (32 : U256) msg.caller.toU256) (0 : U256) (keccak kb394)) 0 kb405)
    (hks405 : kb405.size = 64)
    (hm417 : Holds (writeWord (writeWord (writeWord (writeWord (writeWord (writeWord mem (96 : U256) x0) (32 : U256) m385) (0 : U256) (1 : U256)) (32 : U256) msg.caller.toU256) (0 : U256) (keccak kb394)) (128 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb405)))) 128 (wordBytes m417))
    (hcond : (lessThan m417 (loadWord msg.data 68 32)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 378 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 423 (vyperERC20_block_378_fallthrough_stack (R := R)) (vyperERC20_block_378_fallthrough_memory (msg := msg) (mem := mem) (st := st) (x0 := x0) (m385 := m385) (kb394 := kb394) (kb405 := kb405)) rdata st C' := by
  obtain ⟨C, -, h⟩ := vyperERC20_block_378_fallthrough hF hstack hm385 hk394 hks394 hk405 hks405 hm417 hcond h
  exact ⟨C, h⟩

/-- Final memory for bytecode block summary `vyperERC20_block_423_taken`. -/
abbrev vyperERC20_block_423_taken_memory {mem : ByteArray} {m429 : U256} : ByteArray :=
  (writeWord (writeWord mem (32 : U256) m429) (0 : U256) (0 : U256))

/-- Automatically generated RD summary for bytecode block at pc 423. -/
theorem vyperERC20_block_423_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m429 : U256} {kb438 : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hm429 : Holds mem 64 (wordBytes m429))
    (hk438 : Holds (writeWord (writeWord mem (32 : U256) m429) (0 : U256) (0 : U256)) 0 kb438)
    (hks438 : kb438.size = 64)
    (hcond : (lessThan (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb438))) (loadWord msg.data 68 32)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 423 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork vyperERC20Bytecode msg g e0 801 R (vyperERC20_block_423_taken_memory (mem := mem) (m429 := m429)) rdata st C' := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 331) rfl).drop 62 423 rfl
  have r1 := r0.push1 (68 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldataload d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (64 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.mloadHolds d4.head hm429
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (32 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push0 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.mstoreW d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (64 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.push0 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.keccakHolds d11.head hk438 hks438 rfl
  have d12 := d11.next 1 rfl
  obtain ⟨C1, hC1, r13⟩ := r12.sload d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.lt d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (801 : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jumpiT d15.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 801) rfl rfl)
  exact ⟨_, by omega, r16⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_423_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m429 : U256} {kb438 : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hm429 : Holds mem 64 (wordBytes m429))
    (hk438 : Holds (writeWord (writeWord mem (32 : U256) m429) (0 : U256) (0 : U256)) 0 kb438)
    (hks438 : kb438.size = 64)
    (hcond : (lessThan (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb438))) (loadWord msg.data 68 32)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 423 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 801 R (vyperERC20_block_423_taken_memory (mem := mem) (m429 := m429)) rdata st C' := by
  obtain ⟨C, -, h⟩ := vyperERC20_block_423_taken hF hstack hm429 hk438 hks438 hcond h
  exact ⟨C, h⟩

/-- Final memory for bytecode block summary `vyperERC20_block_423_fallthrough`. -/
abbrev vyperERC20_block_423_fallthrough_memory {mem : ByteArray} {m429 : U256} : ByteArray :=
  (writeWord (writeWord mem (32 : U256) m429) (0 : U256) (0 : U256))

/-- Automatically generated RD summary for bytecode block at pc 423. -/
theorem vyperERC20_block_423_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m429 : U256} {kb438 : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hm429 : Holds mem 64 (wordBytes m429))
    (hk438 : Holds (writeWord (writeWord mem (32 : U256) m429) (0 : U256) (0 : U256)) 0 kb438)
    (hks438 : kb438.size = 64)
    (hcond : (lessThan (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb438))) (loadWord msg.data 68 32)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 423 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork vyperERC20Bytecode msg g e0 445 R (vyperERC20_block_423_fallthrough_memory (mem := mem) (m429 := m429)) rdata st C' := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 331) rfl).drop 62 423 rfl
  have r1 := r0.push1 (68 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldataload d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (64 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.mloadHolds d4.head hm429
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (32 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push0 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.mstoreW d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (64 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.push0 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.keccakHolds d11.head hk438 hks438 rfl
  have d12 := d11.next 1 rfl
  obtain ⟨C1, hC1, r13⟩ := r12.sload d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.lt d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (801 : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jumpiNT d15.head hcond
  exact ⟨_, by omega, r16⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_423_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m429 : U256} {kb438 : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hm429 : Holds mem 64 (wordBytes m429))
    (hk438 : Holds (writeWord (writeWord mem (32 : U256) m429) (0 : U256) (0 : U256)) 0 kb438)
    (hks438 : kb438.size = 64)
    (hcond : (lessThan (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb438))) (loadWord msg.data 68 32)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 423 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 445 R (vyperERC20_block_423_fallthrough_memory (mem := mem) (m429 := m429)) rdata st C' := by
  obtain ⟨C, -, h⟩ := vyperERC20_block_423_fallthrough hF hstack hm429 hk438 hks438 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `vyperERC20_block_445_taken`. -/
abbrev vyperERC20_block_445_taken_stack {msg : Message fork} {R : List U256} {m447 : U256} : List U256 :=
  ((m447 - (loadWord msg.data 68 32)) :: (loadWord msg.data 68 32) :: m447 :: R)

/-- Automatically generated RD summary for bytecode block at pc 445. -/
theorem vyperERC20_block_445_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m447 : U256}
    (hstack : R.length + 5 ≤ 1024)
    (hm447 : Holds mem 128 (wordBytes m447))
    (hcond : (greaterThan (m447 - (loadWord msg.data 68 32)) m447) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 445 R mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 801 (vyperERC20_block_445_taken_stack (msg := msg) (R := R) (m447 := m447)) mem rdata st (C + (43)) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 331) rfl).drop 78 445 rfl
  have r1 := r0.push1 (128 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mloadHolds d1.head hm447
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (68 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.calldataload d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup3 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.sub d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.dup3 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup2 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.gt d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (801 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jumpiT d11.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 801) rfl rfl)
  exact RD.normalizeCounters r12 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_445_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m447 : U256}
    (hstack : R.length + 5 ≤ 1024)
    (hm447 : Holds mem 128 (wordBytes m447))
    (hcond : (greaterThan (m447 - (loadWord msg.data 68 32)) m447) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 445 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 801 (vyperERC20_block_445_taken_stack (msg := msg) (R := R) (m447 := m447)) mem rdata st C' := by
  exact RD.pack (vyperERC20_block_445_taken hF hstack hm447 hcond h)

/-- Final stack for bytecode block summary `vyperERC20_block_445_fallthrough`. -/
abbrev vyperERC20_block_445_fallthrough_stack {msg : Message fork} {R : List U256} {m447 : U256} : List U256 :=
  ((m447 - (loadWord msg.data 68 32)) :: (loadWord msg.data 68 32) :: m447 :: R)

/-- Automatically generated RD summary for bytecode block at pc 445. -/
theorem vyperERC20_block_445_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m447 : U256}
    (hstack : R.length + 5 ≤ 1024)
    (hm447 : Holds mem 128 (wordBytes m447))
    (hcond : (greaterThan (m447 - (loadWord msg.data 68 32)) m447) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 445 R mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 461 (vyperERC20_block_445_fallthrough_stack (msg := msg) (R := R) (m447 := m447)) mem rdata st (C + (43)) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 331) rfl).drop 78 445 rfl
  have r1 := r0.push1 (128 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mloadHolds d1.head hm447
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (68 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.calldataload d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup3 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.sub d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.dup3 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup2 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.gt d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (801 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jumpiNT d11.head hcond
  exact RD.normalizeCounters r12 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_445_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m447 : U256}
    (hstack : R.length + 5 ≤ 1024)
    (hm447 : Holds mem 128 (wordBytes m447))
    (hcond : (greaterThan (m447 - (loadWord msg.data 68 32)) m447) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 445 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 461 (vyperERC20_block_445_fallthrough_stack (msg := msg) (R := R) (m447 := m447)) mem rdata st C' := by
  exact RD.pack (vyperERC20_block_445_fallthrough hF hstack hm447 hcond h)

/-- Final stack for bytecode block summary `vyperERC20_block_461_taken`. -/
abbrev vyperERC20_block_461_taken_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {R : List U256} {kb489 : ByteArray} {kb505 : ByteArray} : List U256 :=
  ((((sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb489)) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb505))) - (loadWord msg.data 68 32)) :: (loadWord msg.data 68 32) :: ((sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb489)) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb505))) :: (keccak kb505) :: R)

/-- Final memory for bytecode block summary `vyperERC20_block_461_taken`. -/
abbrev vyperERC20_block_461_taken_memory {msg : Message fork} {mem : ByteArray} {m469 : U256} {kb478 : ByteArray} {m496 : U256} : ByteArray :=
  (writeWord (writeWord (writeWord (writeWord (writeWord (writeWord mem (32 : U256) m469) (0 : U256) (1 : U256)) (32 : U256) msg.caller.toU256) (0 : U256) (keccak kb478)) (32 : U256) m496) (0 : U256) (0 : U256))

/-- Automatically generated RD summary for bytecode block at pc 461. -/
theorem vyperERC20_block_461_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256} {m469 : U256} {kb478 kb489 : ByteArray} {m496 : U256} {kb505 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hm469 : Holds mem 64 (wordBytes m469))
    (hk478 : Holds (writeWord (writeWord mem (32 : U256) m469) (0 : U256) (1 : U256)) 0 kb478)
    (hks478 : kb478.size = 64)
    (hk489 : Holds (writeWord (writeWord (writeWord (writeWord mem (32 : U256) m469) (0 : U256) (1 : U256)) (32 : U256) msg.caller.toU256) (0 : U256) (keccak kb478)) 0 kb489)
    (hks489 : kb489.size = 64)
    (hstatic : msg.isStatic = false)
    (hm496 : Holds (writeWord (writeWord (writeWord (writeWord mem (32 : U256) m469) (0 : U256) (1 : U256)) (32 : U256) msg.caller.toU256) (0 : U256) (keccak kb478)) 64 (wordBytes m496))
    (hk505 : Holds (writeWord (writeWord (writeWord (writeWord (writeWord (writeWord mem (32 : U256) m469) (0 : U256) (1 : U256)) (32 : U256) msg.caller.toU256) (0 : U256) (keccak kb478)) (32 : U256) m496) (0 : U256) (0 : U256)) 0 kb505)
    (hks505 : kb505.size = 64)
    (hcond : (greaterThan (((sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb489)) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb505))) - (loadWord msg.data 68 32)) ((sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb489)) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb505)))) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 461 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork vyperERC20Bytecode msg g e0 801 (vyperERC20_block_461_taken_stack (msg := msg) (st := st) (x0 := x0) (R := R) (kb489 := kb489) (kb505 := kb505)) (vyperERC20_block_461_taken_memory (msg := msg) (mem := mem) (m469 := m469) (kb478 := kb478) (m496 := m496)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb489)) x0) C' := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 331) rfl).drop 90 461 rfl
  have r1 := r0.swap1 d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (1 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (64 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.mloadHolds d6.head hm469
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (32 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.mstoreW d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push0 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.mstoreW d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (64 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.push0 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.keccakHolds d13.head hk478 hks478 rfl
  have d14 := d13.next 1 rfl
  have r15 := r14.dup1 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.caller d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (32 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.mstoreW d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.push0 d18.head (by rd_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.mstoreW d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (64 : U256) d20.head d20.data (by rd_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.push0 d21.head (by rd_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.keccakHolds d22.head hk489 hks489 rfl
  have d23 := d22.next 1 rfl
  have r24 := r23.swap1 d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.pop d24.head
  have d25 := d24.next 1 rfl
  obtain ⟨C1, hC1, r26⟩ := r25.sstore d25.head hstatic
  have d26 := d25.next 1 rfl
  have r27 := r26.push0 d26.head (by rd_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.push1 (64 : U256) d27.head d27.data (by rd_ov)
  have d28 := d27.next 2 rfl
  have r29 := r28.mloadHolds d28.head hm496
  have d29 := d28.next 1 rfl
  have r30 := r29.push1 (32 : U256) d29.head d29.data (by rd_ov)
  have d30 := d29.next 2 rfl
  have r31 := r30.mstoreW d30.head
  have d31 := d30.next 1 rfl
  have r32 := r31.push0 d31.head (by rd_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.mstoreW d32.head
  have d33 := d32.next 1 rfl
  have r34 := r33.push1 (64 : U256) d33.head d33.data (by rd_ov)
  have d34 := d33.next 2 rfl
  have r35 := r34.push0 d34.head (by rd_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.keccakHolds d35.head hk505 hks505 rfl
  have d36 := d35.next 1 rfl
  have r37 := r36.dup1 d36.head (by rd_ov)
  have d37 := d36.next 1 rfl
  obtain ⟨C2, hC2, r38⟩ := r37.sload d37.head (by rd_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.push1 (68 : U256) d38.head d38.data (by rd_ov)
  have d39 := d38.next 2 rfl
  have r40 := r39.calldataload d39.head
  have d40 := d39.next 1 rfl
  have r41 := r40.dup1 d40.head (by rd_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.dup3 d41.head (by rd_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.sub d42.head
  have d43 := d42.next 1 rfl
  have r44 := r43.dup3 d43.head (by rd_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.dup2 d44.head (by rd_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.gt d45.head
  have d46 := d45.next 1 rfl
  have r47 := r46.push2 (801 : U256) d46.head d46.data (by rd_ov)
  have d47 := d46.next 3 rfl
  have r48 := r47.jumpiT d47.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 801) rfl rfl)
  exact ⟨_, by omega, r48⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_461_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256} {m469 : U256} {kb478 kb489 : ByteArray} {m496 : U256} {kb505 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hm469 : Holds mem 64 (wordBytes m469))
    (hk478 : Holds (writeWord (writeWord mem (32 : U256) m469) (0 : U256) (1 : U256)) 0 kb478)
    (hks478 : kb478.size = 64)
    (hk489 : Holds (writeWord (writeWord (writeWord (writeWord mem (32 : U256) m469) (0 : U256) (1 : U256)) (32 : U256) msg.caller.toU256) (0 : U256) (keccak kb478)) 0 kb489)
    (hks489 : kb489.size = 64)
    (hstatic : msg.isStatic = false)
    (hm496 : Holds (writeWord (writeWord (writeWord (writeWord mem (32 : U256) m469) (0 : U256) (1 : U256)) (32 : U256) msg.caller.toU256) (0 : U256) (keccak kb478)) 64 (wordBytes m496))
    (hk505 : Holds (writeWord (writeWord (writeWord (writeWord (writeWord (writeWord mem (32 : U256) m469) (0 : U256) (1 : U256)) (32 : U256) msg.caller.toU256) (0 : U256) (keccak kb478)) (32 : U256) m496) (0 : U256) (0 : U256)) 0 kb505)
    (hks505 : kb505.size = 64)
    (hcond : (greaterThan (((sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb489)) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb505))) - (loadWord msg.data 68 32)) ((sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb489)) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb505)))) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 461 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 801 (vyperERC20_block_461_taken_stack (msg := msg) (st := st) (x0 := x0) (R := R) (kb489 := kb489) (kb505 := kb505)) (vyperERC20_block_461_taken_memory (msg := msg) (mem := mem) (m469 := m469) (kb478 := kb478) (m496 := m496)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb489)) x0) C' := by
  obtain ⟨C, -, h⟩ := vyperERC20_block_461_taken hF hstack hm469 hk478 hks478 hk489 hks489 hstatic hm496 hk505 hks505 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `vyperERC20_block_461_fallthrough`. -/
abbrev vyperERC20_block_461_fallthrough_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {R : List U256} {kb489 : ByteArray} {kb505 : ByteArray} : List U256 :=
  ((((sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb489)) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb505))) - (loadWord msg.data 68 32)) :: (loadWord msg.data 68 32) :: ((sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb489)) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb505))) :: (keccak kb505) :: R)

/-- Final memory for bytecode block summary `vyperERC20_block_461_fallthrough`. -/
abbrev vyperERC20_block_461_fallthrough_memory {msg : Message fork} {mem : ByteArray} {m469 : U256} {kb478 : ByteArray} {m496 : U256} : ByteArray :=
  (writeWord (writeWord (writeWord (writeWord (writeWord (writeWord mem (32 : U256) m469) (0 : U256) (1 : U256)) (32 : U256) msg.caller.toU256) (0 : U256) (keccak kb478)) (32 : U256) m496) (0 : U256) (0 : U256))

/-- Automatically generated RD summary for bytecode block at pc 461. -/
theorem vyperERC20_block_461_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256} {m469 : U256} {kb478 kb489 : ByteArray} {m496 : U256} {kb505 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hm469 : Holds mem 64 (wordBytes m469))
    (hk478 : Holds (writeWord (writeWord mem (32 : U256) m469) (0 : U256) (1 : U256)) 0 kb478)
    (hks478 : kb478.size = 64)
    (hk489 : Holds (writeWord (writeWord (writeWord (writeWord mem (32 : U256) m469) (0 : U256) (1 : U256)) (32 : U256) msg.caller.toU256) (0 : U256) (keccak kb478)) 0 kb489)
    (hks489 : kb489.size = 64)
    (hstatic : msg.isStatic = false)
    (hm496 : Holds (writeWord (writeWord (writeWord (writeWord mem (32 : U256) m469) (0 : U256) (1 : U256)) (32 : U256) msg.caller.toU256) (0 : U256) (keccak kb478)) 64 (wordBytes m496))
    (hk505 : Holds (writeWord (writeWord (writeWord (writeWord (writeWord (writeWord mem (32 : U256) m469) (0 : U256) (1 : U256)) (32 : U256) msg.caller.toU256) (0 : U256) (keccak kb478)) (32 : U256) m496) (0 : U256) (0 : U256)) 0 kb505)
    (hks505 : kb505.size = 64)
    (hcond : (greaterThan (((sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb489)) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb505))) - (loadWord msg.data 68 32)) ((sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb489)) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb505)))) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 461 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork vyperERC20Bytecode msg g e0 521 (vyperERC20_block_461_fallthrough_stack (msg := msg) (st := st) (x0 := x0) (R := R) (kb489 := kb489) (kb505 := kb505)) (vyperERC20_block_461_fallthrough_memory (msg := msg) (mem := mem) (m469 := m469) (kb478 := kb478) (m496 := m496)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb489)) x0) C' := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 331) rfl).drop 90 461 rfl
  have r1 := r0.swap1 d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (1 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (64 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.mloadHolds d6.head hm469
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (32 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.mstoreW d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push0 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.mstoreW d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (64 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.push0 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.keccakHolds d13.head hk478 hks478 rfl
  have d14 := d13.next 1 rfl
  have r15 := r14.dup1 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.caller d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (32 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.mstoreW d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.push0 d18.head (by rd_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.mstoreW d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (64 : U256) d20.head d20.data (by rd_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.push0 d21.head (by rd_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.keccakHolds d22.head hk489 hks489 rfl
  have d23 := d22.next 1 rfl
  have r24 := r23.swap1 d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.pop d24.head
  have d25 := d24.next 1 rfl
  obtain ⟨C1, hC1, r26⟩ := r25.sstore d25.head hstatic
  have d26 := d25.next 1 rfl
  have r27 := r26.push0 d26.head (by rd_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.push1 (64 : U256) d27.head d27.data (by rd_ov)
  have d28 := d27.next 2 rfl
  have r29 := r28.mloadHolds d28.head hm496
  have d29 := d28.next 1 rfl
  have r30 := r29.push1 (32 : U256) d29.head d29.data (by rd_ov)
  have d30 := d29.next 2 rfl
  have r31 := r30.mstoreW d30.head
  have d31 := d30.next 1 rfl
  have r32 := r31.push0 d31.head (by rd_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.mstoreW d32.head
  have d33 := d32.next 1 rfl
  have r34 := r33.push1 (64 : U256) d33.head d33.data (by rd_ov)
  have d34 := d33.next 2 rfl
  have r35 := r34.push0 d34.head (by rd_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.keccakHolds d35.head hk505 hks505 rfl
  have d36 := d35.next 1 rfl
  have r37 := r36.dup1 d36.head (by rd_ov)
  have d37 := d36.next 1 rfl
  obtain ⟨C2, hC2, r38⟩ := r37.sload d37.head (by rd_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.push1 (68 : U256) d38.head d38.data (by rd_ov)
  have d39 := d38.next 2 rfl
  have r40 := r39.calldataload d39.head
  have d40 := d39.next 1 rfl
  have r41 := r40.dup1 d40.head (by rd_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.dup3 d41.head (by rd_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.sub d42.head
  have d43 := d42.next 1 rfl
  have r44 := r43.dup3 d43.head (by rd_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.dup2 d44.head (by rd_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.gt d45.head
  have d46 := d45.next 1 rfl
  have r47 := r46.push2 (801 : U256) d46.head d46.data (by rd_ov)
  have d47 := d46.next 3 rfl
  have r48 := r47.jumpiNT d47.head hcond
  exact ⟨_, by omega, r48⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_461_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256} {m469 : U256} {kb478 kb489 : ByteArray} {m496 : U256} {kb505 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hm469 : Holds mem 64 (wordBytes m469))
    (hk478 : Holds (writeWord (writeWord mem (32 : U256) m469) (0 : U256) (1 : U256)) 0 kb478)
    (hks478 : kb478.size = 64)
    (hk489 : Holds (writeWord (writeWord (writeWord (writeWord mem (32 : U256) m469) (0 : U256) (1 : U256)) (32 : U256) msg.caller.toU256) (0 : U256) (keccak kb478)) 0 kb489)
    (hks489 : kb489.size = 64)
    (hstatic : msg.isStatic = false)
    (hm496 : Holds (writeWord (writeWord (writeWord (writeWord mem (32 : U256) m469) (0 : U256) (1 : U256)) (32 : U256) msg.caller.toU256) (0 : U256) (keccak kb478)) 64 (wordBytes m496))
    (hk505 : Holds (writeWord (writeWord (writeWord (writeWord (writeWord (writeWord mem (32 : U256) m469) (0 : U256) (1 : U256)) (32 : U256) msg.caller.toU256) (0 : U256) (keccak kb478)) (32 : U256) m496) (0 : U256) (0 : U256)) 0 kb505)
    (hks505 : kb505.size = 64)
    (hcond : (greaterThan (((sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb489)) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb505))) - (loadWord msg.data 68 32)) ((sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb489)) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb505)))) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 461 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 521 (vyperERC20_block_461_fallthrough_stack (msg := msg) (st := st) (x0 := x0) (R := R) (kb489 := kb489) (kb505 := kb505)) (vyperERC20_block_461_fallthrough_memory (msg := msg) (mem := mem) (m469 := m469) (kb478 := kb478) (m496 := m496)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb489)) x0) C' := by
  obtain ⟨C, -, h⟩ := vyperERC20_block_461_fallthrough hF hstack hm469 hk478 hks478 hk489 hks489 hstatic hm496 hk505 hks505 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `vyperERC20_block_521_taken`. -/
abbrev vyperERC20_block_521_taken_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {x3 : U256} {R : List U256} {kb540 : ByteArray} : List U256 :=
  ((((sstoreState st msg.currentTarget (U256.toBeBytes x3) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb540))) + (loadWord msg.data 68 32)) :: (loadWord msg.data 68 32) :: ((sstoreState st msg.currentTarget (U256.toBeBytes x3) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb540))) :: (keccak kb540) :: R)

/-- Final memory for bytecode block summary `vyperERC20_block_521_taken`. -/
abbrev vyperERC20_block_521_taken_memory {mem : ByteArray} {m531 : U256} : ByteArray :=
  (writeWord (writeWord mem (32 : U256) m531) (0 : U256) (0 : U256))

/-- Automatically generated RD summary for bytecode block at pc 521. -/
theorem vyperERC20_block_521_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256} {m531 : U256} {kb540 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hm531 : Holds mem 96 (wordBytes m531))
    (hk540 : Holds (writeWord (writeWord mem (32 : U256) m531) (0 : U256) (0 : U256)) 0 kb540)
    (hks540 : kb540.size = 64)
    (hcond : (lessThan (((sstoreState st msg.currentTarget (U256.toBeBytes x3) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb540))) + (loadWord msg.data 68 32)) ((sstoreState st msg.currentTarget (U256.toBeBytes x3) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb540)))) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 521 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork vyperERC20Bytecode msg g e0 801 (vyperERC20_block_521_taken_stack (msg := msg) (st := st) (x0 := x0) (x3 := x3) (R := R) (kb540 := kb540)) (vyperERC20_block_521_taken_memory (mem := mem) (m531 := m531)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes x3) x0) C' := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 331) rfl).drop 138 521 rfl
  have r1 := r0.swap1 d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  obtain ⟨C1, hC1, r6⟩ := r5.sstore d5.head hstatic
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push0 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (96 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.mloadHolds d9.head hm531
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (32 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push0 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.mstoreW d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (64 : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.push0 d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.keccakHolds d16.head hk540 hks540 rfl
  have d17 := d16.next 1 rfl
  have r18 := r17.dup1 d17.head (by rd_ov)
  have d18 := d17.next 1 rfl
  obtain ⟨C2, hC2, r19⟩ := r18.sload d18.head (by rd_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push1 (68 : U256) d19.head d19.data (by rd_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.calldataload d20.head
  have d21 := d20.next 1 rfl
  have r22 := r21.dup1 d21.head (by rd_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup3 d22.head (by rd_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.add d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.dup3 d24.head (by rd_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.dup2 d25.head (by rd_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.lt d26.head
  have d27 := d26.next 1 rfl
  have r28 := r27.push2 (801 : U256) d27.head d27.data (by rd_ov)
  have d28 := d27.next 3 rfl
  have r29 := r28.jumpiT d28.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 801) rfl rfl)
  exact ⟨_, by omega, r29⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_521_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256} {m531 : U256} {kb540 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hm531 : Holds mem 96 (wordBytes m531))
    (hk540 : Holds (writeWord (writeWord mem (32 : U256) m531) (0 : U256) (0 : U256)) 0 kb540)
    (hks540 : kb540.size = 64)
    (hcond : (lessThan (((sstoreState st msg.currentTarget (U256.toBeBytes x3) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb540))) + (loadWord msg.data 68 32)) ((sstoreState st msg.currentTarget (U256.toBeBytes x3) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb540)))) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 521 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 801 (vyperERC20_block_521_taken_stack (msg := msg) (st := st) (x0 := x0) (x3 := x3) (R := R) (kb540 := kb540)) (vyperERC20_block_521_taken_memory (mem := mem) (m531 := m531)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes x3) x0) C' := by
  obtain ⟨C, -, h⟩ := vyperERC20_block_521_taken hF hstack hstatic hm531 hk540 hks540 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `vyperERC20_block_521_fallthrough`. -/
abbrev vyperERC20_block_521_fallthrough_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {x3 : U256} {R : List U256} {kb540 : ByteArray} : List U256 :=
  ((((sstoreState st msg.currentTarget (U256.toBeBytes x3) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb540))) + (loadWord msg.data 68 32)) :: (loadWord msg.data 68 32) :: ((sstoreState st msg.currentTarget (U256.toBeBytes x3) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb540))) :: (keccak kb540) :: R)

/-- Final memory for bytecode block summary `vyperERC20_block_521_fallthrough`. -/
abbrev vyperERC20_block_521_fallthrough_memory {mem : ByteArray} {m531 : U256} : ByteArray :=
  (writeWord (writeWord mem (32 : U256) m531) (0 : U256) (0 : U256))

/-- Automatically generated RD summary for bytecode block at pc 521. -/
theorem vyperERC20_block_521_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256} {m531 : U256} {kb540 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hm531 : Holds mem 96 (wordBytes m531))
    (hk540 : Holds (writeWord (writeWord mem (32 : U256) m531) (0 : U256) (0 : U256)) 0 kb540)
    (hks540 : kb540.size = 64)
    (hcond : (lessThan (((sstoreState st msg.currentTarget (U256.toBeBytes x3) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb540))) + (loadWord msg.data 68 32)) ((sstoreState st msg.currentTarget (U256.toBeBytes x3) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb540)))) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 521 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork vyperERC20Bytecode msg g e0 556 (vyperERC20_block_521_fallthrough_stack (msg := msg) (st := st) (x0 := x0) (x3 := x3) (R := R) (kb540 := kb540)) (vyperERC20_block_521_fallthrough_memory (mem := mem) (m531 := m531)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes x3) x0) C' := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 331) rfl).drop 138 521 rfl
  have r1 := r0.swap1 d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  obtain ⟨C1, hC1, r6⟩ := r5.sstore d5.head hstatic
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push0 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (96 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.mloadHolds d9.head hm531
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (32 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push0 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.mstoreW d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (64 : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.push0 d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.keccakHolds d16.head hk540 hks540 rfl
  have d17 := d16.next 1 rfl
  have r18 := r17.dup1 d17.head (by rd_ov)
  have d18 := d17.next 1 rfl
  obtain ⟨C2, hC2, r19⟩ := r18.sload d18.head (by rd_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push1 (68 : U256) d19.head d19.data (by rd_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.calldataload d20.head
  have d21 := d20.next 1 rfl
  have r22 := r21.dup1 d21.head (by rd_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup3 d22.head (by rd_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.add d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.dup3 d24.head (by rd_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.dup2 d25.head (by rd_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.lt d26.head
  have d27 := d26.next 1 rfl
  have r28 := r27.push2 (801 : U256) d27.head d27.data (by rd_ov)
  have d28 := d27.next 3 rfl
  have r29 := r28.jumpiNT d28.head hcond
  exact ⟨_, by omega, r29⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_521_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256} {m531 : U256} {kb540 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hm531 : Holds mem 96 (wordBytes m531))
    (hk540 : Holds (writeWord (writeWord mem (32 : U256) m531) (0 : U256) (0 : U256)) 0 kb540)
    (hks540 : kb540.size = 64)
    (hcond : (lessThan (((sstoreState st msg.currentTarget (U256.toBeBytes x3) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb540))) + (loadWord msg.data 68 32)) ((sstoreState st msg.currentTarget (U256.toBeBytes x3) x0).getStorage msg.currentTarget (U256.toBeBytes (keccak kb540)))) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 521 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 556 (vyperERC20_block_521_fallthrough_stack (msg := msg) (st := st) (x0 := x0) (x3 := x3) (R := R) (kb540 := kb540)) (vyperERC20_block_521_fallthrough_memory (mem := mem) (m531 := m531)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes x3) x0) C' := by
  obtain ⟨C, -, h⟩ := vyperERC20_block_521_fallthrough hF hstack hstatic hm531 hk540 hks540 hcond h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 556. -/
theorem vyperERC20_block_556 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256} {m565 m568 : U256} {out : ByteArray}
    (hstack : R.length + 5 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hm565 : Holds mem 96 (wordBytes m565))
    (hm568 : Holds mem 64 (wordBytes m568))
    (hret : Holds (writeWord (grow (writeWord mem (160 : U256) (loadWord msg.data 68 32)) [((160 : U256), (32 : U256))]) (160 : U256) (1 : U256)) 160 out)
    (hretsize : out.size = 32)
    (h : RD fork vyperERC20Bytecode msg g e0 556 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RDret fork msg e0 (sstoreState st msg.currentTarget (U256.toBeBytes x3) x0) out := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 331) rfl).drop 167 556 rfl
  have r1 := r0.swap1 d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  obtain ⟨C1, hC1, r6⟩ := r5.sstore d5.head hstatic
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (96 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.mloadHolds d8.head hm565
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (64 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.mloadHolds d10.head hm568
  have d11 := d10.next 1 rfl
  have r12 := r11.push32 (0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 33 rfl
  have r13 := r12.push1 (68 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.calldataload d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (160 : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.mstoreW d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (32 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.push1 (160 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.log3 d18.head hstatic
  have d19 := d18.next 1 rfl
  have r20 := r19.push1 (1 : U256) d19.head d19.data (by rd_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.push1 (160 : U256) d20.head d20.data (by rd_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.mstoreW d21.head
  have d22 := d21.next 1 rfl
  have r23 := r22.push1 (32 : U256) d22.head d22.data (by rd_ov)
  have d23 := d22.next 2 rfl
  have r24 := r23.push1 (160 : U256) d23.head d23.data (by rd_ov)
  have d24 := d23.next 2 rfl
  exact r24.retHolds d24.head hret hretsize

/-- Automatically generated RD summary for bytecode block at pc 623. -/
theorem vyperERC20_block_623_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (1889567281 : U256)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 623 (x0 :: R) mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 797 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.VyperERC20.Bytecode.decodes_code hF (t := 623) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (1889567281 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (797 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 797) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_623_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (1889567281 : U256)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 623 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 797 (x0 :: R) mem rdata st C' := by
  exact RD.pack (vyperERC20_block_623_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 623. -/
theorem vyperERC20_block_623_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (1889567281 : U256)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 623 (x0 :: R) mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 635 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.VyperERC20.Bytecode.decodes_code hF (t := 623) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (1889567281 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (797 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_623_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (1889567281 : U256)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 623 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 635 (x0 :: R) mem rdata st C' := by
  exact RD.pack (vyperERC20_block_623_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 635. -/
theorem vyperERC20_block_635_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (36 : U256))) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 635 R mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 801 R mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 623) rfl).drop 6 635 rfl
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
  have r6 := r5.push2 (801 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 801) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_635_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (36 : U256))) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 635 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 801 R mem rdata st C' := by
  exact RD.pack (vyperERC20_block_635_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 635. -/
theorem vyperERC20_block_635_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (36 : U256))) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 635 R mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 645 R mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 623) rfl).drop 6 635 rfl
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
  have r6 := r5.push2 (801 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_635_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (36 : U256))) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 635 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 645 R mem rdata st C' := by
  exact RD.pack (vyperERC20_block_635_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `vyperERC20_block_645_taken`. -/
abbrev vyperERC20_block_645_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((loadWord msg.data 4 32) :: R)

/-- Automatically generated RD summary for bytecode block at pc 645. -/
theorem vyperERC20_block_645_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseShr (160 : U256) (loadWord msg.data 4 32)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 645 R mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 801 (vyperERC20_block_645_taken_stack (msg := msg) (R := R)) mem rdata st (C + (28)) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 623) rfl).drop 13 645 rfl
  have r1 := r0.push1 (4 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldataload d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (160 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shr d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (801 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 801) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_645_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseShr (160 : U256) (loadWord msg.data 4 32)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 645 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 801 (vyperERC20_block_645_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (vyperERC20_block_645_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `vyperERC20_block_645_fallthrough`. -/
abbrev vyperERC20_block_645_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((loadWord msg.data 4 32) :: R)

/-- Automatically generated RD summary for bytecode block at pc 645. -/
theorem vyperERC20_block_645_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseShr (160 : U256) (loadWord msg.data 4 32)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 645 R mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 656 (vyperERC20_block_645_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (28)) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 623) rfl).drop 13 645 rfl
  have r1 := r0.push1 (4 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldataload d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (160 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shr d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (801 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_645_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseShr (160 : U256) (loadWord msg.data 4 32)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 645 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 656 (vyperERC20_block_645_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (vyperERC20_block_645_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 656. -/
theorem vyperERC20_block_656 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m662 : U256} {kb671 out : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hm662 : Holds (writeWord mem (64 : U256) x0) 64 (wordBytes m662))
    (hk671 : Holds (writeWord (writeWord (writeWord mem (64 : U256) x0) (32 : U256) m662) (0 : U256) (0 : U256)) 0 kb671)
    (hks671 : kb671.size = 64)
    (hret : Holds (writeWord (writeWord (writeWord (writeWord mem (64 : U256) x0) (32 : U256) m662) (0 : U256) (0 : U256)) (96 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb671)))) 96 out)
    (hretsize : out.size = 32)
    (h : RD fork vyperERC20Bytecode msg g e0 656 (x0 :: R) mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 623) rfl).drop 20 656 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mstoreW d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (64 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.mloadHolds d4.head hm662
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (32 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push0 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.mstoreW d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (64 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.push0 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.keccakHolds d11.head hk671 hks671 rfl
  have d12 := d11.next 1 rfl
  obtain ⟨C1, hC1, r13⟩ := r12.sload d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (96 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.mstoreW d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (32 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.push1 (96 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  exact r17.retHolds d17.head hret hretsize

/-- Automatically generated RD summary for bytecode block at pc 681. -/
theorem vyperERC20_block_681_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (3714247998 : U256)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 681 (x0 :: R) mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 797 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.VyperERC20.Bytecode.decodes_code hF (t := 681) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (3714247998 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (797 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 797) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_681_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (3714247998 : U256)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 681 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 797 (x0 :: R) mem rdata st C' := by
  exact RD.pack (vyperERC20_block_681_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 681. -/
theorem vyperERC20_block_681_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (3714247998 : U256)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 681 (x0 :: R) mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 693 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.VyperERC20.Bytecode.decodes_code hF (t := 681) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (3714247998 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (797 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_681_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (3714247998 : U256)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 681 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 693 (x0 :: R) mem rdata st C' := by
  exact RD.pack (vyperERC20_block_681_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 693. -/
theorem vyperERC20_block_693_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (68 : U256))) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 693 R mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 801 R mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 681) rfl).drop 6 693 rfl
  have r1 := r0.push1 (68 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldatasize d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.lt d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.or d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (801 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 801) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_693_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (68 : U256))) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 693 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 801 R mem rdata st C' := by
  exact RD.pack (vyperERC20_block_693_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 693. -/
theorem vyperERC20_block_693_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (68 : U256))) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 693 R mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 703 R mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 681) rfl).drop 6 693 rfl
  have r1 := r0.push1 (68 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldatasize d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.lt d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.or d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (801 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_693_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (68 : U256))) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 693 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 703 R mem rdata st C' := by
  exact RD.pack (vyperERC20_block_693_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `vyperERC20_block_703_taken`. -/
abbrev vyperERC20_block_703_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((loadWord msg.data 4 32) :: R)

/-- Automatically generated RD summary for bytecode block at pc 703. -/
theorem vyperERC20_block_703_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseShr (160 : U256) (loadWord msg.data 4 32)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 703 R mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 801 (vyperERC20_block_703_taken_stack (msg := msg) (R := R)) mem rdata st (C + (28)) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 681) rfl).drop 13 703 rfl
  have r1 := r0.push1 (4 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldataload d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (160 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shr d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (801 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 801) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_703_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseShr (160 : U256) (loadWord msg.data 4 32)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 703 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 801 (vyperERC20_block_703_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (vyperERC20_block_703_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `vyperERC20_block_703_fallthrough`. -/
abbrev vyperERC20_block_703_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((loadWord msg.data 4 32) :: R)

/-- Automatically generated RD summary for bytecode block at pc 703. -/
theorem vyperERC20_block_703_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseShr (160 : U256) (loadWord msg.data 4 32)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 703 R mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 714 (vyperERC20_block_703_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (28)) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 681) rfl).drop 13 703 rfl
  have r1 := r0.push1 (4 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldataload d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (160 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shr d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (801 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_703_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseShr (160 : U256) (loadWord msg.data 4 32)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 703 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 714 (vyperERC20_block_703_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (vyperERC20_block_703_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `vyperERC20_block_714_taken`. -/
abbrev vyperERC20_block_714_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((loadWord msg.data 36 32) :: R)

/-- Final memory for bytecode block summary `vyperERC20_block_714_taken`. -/
abbrev vyperERC20_block_714_taken_memory {mem : ByteArray} {x0 : U256} : ByteArray :=
  (writeWord mem (64 : U256) x0)

/-- Automatically generated RD summary for bytecode block at pc 714. -/
theorem vyperERC20_block_714_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseShr (160 : U256) (loadWord msg.data 36 32)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 714 (x0 :: R) mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 801 (vyperERC20_block_714_taken_stack (msg := msg) (R := R)) (vyperERC20_block_714_taken_memory (mem := mem) (x0 := x0)) rdata st (C + (34 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 681) rfl).drop 20 714 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mstoreW d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (36 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.calldataload d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (160 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shr d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (801 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 801) rfl rfl)
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_714_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseShr (160 : U256) (loadWord msg.data 36 32)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 714 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 801 (vyperERC20_block_714_taken_stack (msg := msg) (R := R)) (vyperERC20_block_714_taken_memory (mem := mem) (x0 := x0)) rdata st C' := by
  exact RD.pack (vyperERC20_block_714_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `vyperERC20_block_714_fallthrough`. -/
abbrev vyperERC20_block_714_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((loadWord msg.data 36 32) :: R)

/-- Final memory for bytecode block summary `vyperERC20_block_714_fallthrough`. -/
abbrev vyperERC20_block_714_fallthrough_memory {mem : ByteArray} {x0 : U256} : ByteArray :=
  (writeWord mem (64 : U256) x0)

/-- Automatically generated RD summary for bytecode block at pc 714. -/
theorem vyperERC20_block_714_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseShr (160 : U256) (loadWord msg.data 36 32)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 714 (x0 :: R) mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 728 (vyperERC20_block_714_fallthrough_stack (msg := msg) (R := R)) (vyperERC20_block_714_fallthrough_memory (mem := mem) (x0 := x0)) rdata st (C + (34 + growCost mem [((64 : U256), 32)])) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 681) rfl).drop 20 714 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mstoreW d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (36 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.calldataload d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (160 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shr d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (801 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_714_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseShr (160 : U256) (loadWord msg.data 36 32)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 714 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 728 (vyperERC20_block_714_fallthrough_stack (msg := msg) (R := R)) (vyperERC20_block_714_fallthrough_memory (mem := mem) (x0 := x0)) rdata st C' := by
  exact RD.pack (vyperERC20_block_714_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 728. -/
theorem vyperERC20_block_728 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m735 : U256} {kb744 : ByteArray} {m748 : U256} {kb757 out : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hm735 : Holds (writeWord mem (96 : U256) x0) 64 (wordBytes m735))
    (hk744 : Holds (writeWord (writeWord (writeWord mem (96 : U256) x0) (32 : U256) m735) (0 : U256) (1 : U256)) 0 kb744)
    (hks744 : kb744.size = 64)
    (hm748 : Holds (writeWord (writeWord (writeWord mem (96 : U256) x0) (32 : U256) m735) (0 : U256) (1 : U256)) 96 (wordBytes m748))
    (hk757 : Holds (writeWord (writeWord (writeWord (writeWord (writeWord mem (96 : U256) x0) (32 : U256) m735) (0 : U256) (1 : U256)) (32 : U256) m748) (0 : U256) (keccak kb744)) 0 kb757)
    (hks757 : kb757.size = 64)
    (hret : Holds (writeWord (writeWord (writeWord (writeWord (writeWord (writeWord mem (96 : U256) x0) (32 : U256) m735) (0 : U256) (1 : U256)) (32 : U256) m748) (0 : U256) (keccak kb744)) (128 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb757)))) 128 out)
    (hretsize : out.size = 32)
    (h : RD fork vyperERC20Bytecode msg g e0 728 (x0 :: R) mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 681) rfl).drop 29 728 rfl
  have r1 := r0.push1 (96 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mstoreW d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (1 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (64 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.mloadHolds d4.head hm735
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (32 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push0 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.mstoreW d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (64 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.push0 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.keccakHolds d11.head hk744 hks744 rfl
  have d12 := d11.next 1 rfl
  have r13 := r12.dup1 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (96 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.mloadHolds d14.head hm748
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (32 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.mstoreW d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push0 d17.head (by rd_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.mstoreW d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.push1 (64 : U256) d19.head d19.data (by rd_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.push0 d20.head (by rd_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.keccakHolds d21.head hk757 hks757 rfl
  have d22 := d21.next 1 rfl
  have r23 := r22.swap1 d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.pop d23.head
  have d24 := d23.next 1 rfl
  obtain ⟨C1, hC1, r25⟩ := r24.sload d24.head (by rd_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push1 (128 : U256) d25.head d25.data (by rd_ov)
  have d26 := d25.next 2 rfl
  have r27 := r26.mstoreW d26.head
  have d27 := d26.next 1 rfl
  have r28 := r27.push1 (32 : U256) d27.head d27.data (by rd_ov)
  have d28 := d27.next 2 rfl
  have r29 := r28.push1 (128 : U256) d28.head d28.data (by rd_ov)
  have d29 := d28.next 2 rfl
  exact r29.retHolds d29.head hret hretsize

/-- Automatically generated RD summary for bytecode block at pc 769. -/
theorem vyperERC20_block_769_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (404098525 : U256)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 769 (x0 :: R) mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 797 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.VyperERC20.Bytecode.decodes_code hF (t := 769) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (404098525 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (797 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 797) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_769_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (404098525 : U256)) ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 769 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 797 (x0 :: R) mem rdata st C' := by
  exact RD.pack (vyperERC20_block_769_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 769. -/
theorem vyperERC20_block_769_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (404098525 : U256)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 769 (x0 :: R) mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 781 (x0 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.VyperERC20.Bytecode.decodes_code hF (t := 769) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (404098525 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (797 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_769_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (bitwiseXor x0 (404098525 : U256)) = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 769 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 781 (x0 :: R) mem rdata st C' := by
  exact RD.pack (vyperERC20_block_769_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 781. -/
theorem vyperERC20_block_781_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : msg.value ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 781 R mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 801 R mem rdata st (C + (15)) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 769) rfl).drop 6 781 rfl
  have r1 := r0.callvalue d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (801 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 801) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_781_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : msg.value ≠ 0)
    (h : RD fork vyperERC20Bytecode msg g e0 781 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 801 R mem rdata st C' := by
  exact RD.pack (vyperERC20_block_781_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 781. -/
theorem vyperERC20_block_781_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : msg.value = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 781 R mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 786 R mem rdata st (C + (15)) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 769) rfl).drop 6 781 rfl
  have r1 := r0.callvalue d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (801 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_781_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : msg.value = 0)
    (h : RD fork vyperERC20Bytecode msg g e0 781 R mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 786 R mem rdata st C' := by
  exact RD.pack (vyperERC20_block_781_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 786. -/
theorem vyperERC20_block_786 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {out : ByteArray}
    (hstack : R.length + 2 ≤ 1024)
    (hret : Holds (writeWord mem (64 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) 64 out)
    (hretsize : out.size = 32)
    (h : RD fork vyperERC20Bytecode msg g e0 786 R mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 769) rfl).drop 9 786 rfl
  have r1 := r0.push1 (2 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  obtain ⟨C1, hC1, r2⟩ := r1.sload d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (64 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.mstoreW d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (32 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (64 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  exact r6.retHolds d6.head hret hretsize

/-- Automatically generated RD summary for bytecode block at pc 797. -/
theorem vyperERC20_block_797 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork vyperERC20Bytecode msg g e0 797 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.VyperERC20.Bytecode.decodes_code hF (t := 797) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head

/-- Automatically generated RD summary for bytecode block at pc 801. -/
theorem vyperERC20_block_801 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork vyperERC20Bytecode msg g e0 801 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.VyperERC20.Bytecode.decodes_code hF (t := 801) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head

/-- Final stack for bytecode block summary `vyperERC20_block_805`. -/
abbrev vyperERC20_block_805_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((x0 * x1) :: R)

/-- Automatically generated RD summary for bytecode block at pc 805. -/
theorem vyperERC20_block_805 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (h : RD fork vyperERC20Bytecode msg g e0 805 (x0 :: x1 :: R) mem rdata st C)
    : RD fork vyperERC20Bytecode msg g e0 806 (vyperERC20_block_805_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (5)) := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 801) rfl).drop 4 805 rfl
  have r1 := r0.mul d0.head
  exact RD.normalizeCounters r1 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem vyperERC20_block_805_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (h : RD fork vyperERC20Bytecode msg g e0 805 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork vyperERC20Bytecode msg g e0 806 (vyperERC20_block_805_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (vyperERC20_block_805 hF h)

/- Unsupported instruction boundary at pc 806: push16 (0x6f). No RD transition is asserted. -/

end Examples.VyperERC20.RuntimeBlocks
