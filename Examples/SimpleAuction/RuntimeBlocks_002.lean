import Reasoning.Reach
import Reasoning.Memory
import Reasoning.JumpDest
import Examples.SimpleAuction.Bytecode

namespace SimpleAuction.RuntimeBlocks

open EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `simpleAuction_block_135`. -/
abbrev simpleAuction_block_135_stack {R : List U256} : List U256 :=
  ((122 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 135. -/
theorem simpleAuction_block_135 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 135 (x0 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 555 (simpleAuction_block_135_stack (R := R)) mem rdata st (C + (17)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 135) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (122 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.push2 (555 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 555) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_135_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 135 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 555 (simpleAuction_block_135_stack (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_135 hF hstack h)

/-- Final stack for bytecode block summary `simpleAuction_block_144_taken`. -/
abbrev simpleAuction_block_144_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 144. -/
theorem simpleAuction_block_144_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 144 R mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 155 (simpleAuction_block_144_taken_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 144) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (155 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 155) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_144_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 144 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 155 (simpleAuction_block_144_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_144_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `simpleAuction_block_144_fallthrough`. -/
abbrev simpleAuction_block_144_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 144. -/
theorem simpleAuction_block_144_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 144 R mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 152 (simpleAuction_block_144_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 144) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (155 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_144_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 144 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 152 (simpleAuction_block_144_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_144_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 152. -/
theorem simpleAuction_block_152 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 152 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 144) rfl).drop 6 152 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `simpleAuction_block_155`. -/
abbrev simpleAuction_block_155_stack {msg : Message fork} {st : TransactionState} {R : List U256} : List U256 :=
  ((bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (0 : U256)))) :: (174 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 155. -/
theorem simpleAuction_block_155 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 155 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork simpleAuctionBytecode msg g e0 174 (simpleAuction_block_155_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 155) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨C1, hC1, r4⟩ := r3.sload d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (174 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (1 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (1 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push1 (160 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.shl d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.sub d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.and d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.dup2 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.jump d13.head (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 174) rfl rfl)
  exact ⟨_, by omega, r14⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_155_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 155 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 174 (simpleAuction_block_155_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := simpleAuction_block_155 hF hstack h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `simpleAuction_block_174`. -/
abbrev simpleAuction_block_174_stack {R : List U256} {m177 : U256} : List U256 :=
  (((32 : U256) + m177) :: R)

/-- Final memory for bytecode block summary `simpleAuction_block_174`. -/
abbrev simpleAuction_block_174_memory {mem : ByteArray} {x0 : U256} {m177 : U256} : ByteArray :=
  (writeWord mem m177 (bitwiseAnd x0 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))))

/-- Automatically generated RD summary for bytecode block at pc 174. -/
theorem simpleAuction_block_174 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m177 : U256}
    (hstack : R.length + 5 ≤ 1024)
    (hm177 : Holds mem 64 (wordBytes m177))
    (h : RD fork simpleAuctionBytecode msg g e0 174 (x0 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 194 (simpleAuction_block_174_stack (R := R) (m177 := m177)) (simpleAuction_block_174_memory (mem := mem) (x0 := x0) (m177 := m177)) rdata st (C + (43 + growCost mem [(m177, 32)])) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 174) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm177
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
  have r9 := r8.swap1 d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.swap2 d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.and d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.dup2 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.mstoreW d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (32 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.add d14.head
  exact RD.normalizeCounters r15 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_174_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m177 : U256}
    (hstack : R.length + 5 ≤ 1024)
    (hm177 : Holds mem 64 (wordBytes m177))
    (h : RD fork simpleAuctionBytecode msg g e0 174 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 194 (simpleAuction_block_174_stack (R := R) (m177 := m177)) (simpleAuction_block_174_memory (mem := mem) (x0 := x0) (m177 := m177)) rdata st C' := by
  exact RD.pack (simpleAuction_block_174 hF hstack hm177 h)

/-- Automatically generated RD summary for bytecode block at pc 194. -/
theorem simpleAuction_block_194 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m197 : U256} {out : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hm197 : Holds mem 64 (wordBytes m197))
    (hret : Holds mem m197.toNat out)
    (hretsize : out.size = (x0 - m197).toNat)
    (h : RD fork simpleAuctionBytecode msg g e0 194 (x0 :: R) mem rdata st C)
    : RDret fork msg e0 st out := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 194) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm197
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

/-- Final stack for bytecode block summary `simpleAuction_block_203_taken`. -/
abbrev simpleAuction_block_203_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 203. -/
theorem simpleAuction_block_203_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 203 R mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 214 (simpleAuction_block_203_taken_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 203) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (214 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 214) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_203_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 203 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 214 (simpleAuction_block_203_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_203_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `simpleAuction_block_203_fallthrough`. -/
abbrev simpleAuction_block_203_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 203. -/
theorem simpleAuction_block_203_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 203 R mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 211 (simpleAuction_block_203_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 203) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (214 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_203_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 203 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 211 (simpleAuction_block_203_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_203_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 211. -/
theorem simpleAuction_block_211 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 211 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 203) rfl).drop 6 211 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `simpleAuction_block_214`. -/
abbrev simpleAuction_block_214_stack {R : List U256} : List U256 :=
  ((223 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 214. -/
theorem simpleAuction_block_214 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 214 (x0 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 809 (simpleAuction_block_214_stack (R := R)) mem rdata st (C + (17)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 214) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (223 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.push2 (809 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 809) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_214_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 214 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 809 (simpleAuction_block_214_stack (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_214 hF hstack h)

/-- Final stack for bytecode block summary `simpleAuction_block_223`. -/
abbrev simpleAuction_block_223_stack {R : List U256} {m226 : U256} : List U256 :=
  (((32 : U256) + m226) :: R)

/-- Final memory for bytecode block summary `simpleAuction_block_223`. -/
abbrev simpleAuction_block_223_memory {mem : ByteArray} {x0 : U256} {m226 : U256} : ByteArray :=
  (writeWord mem m226 (isZero (isZero x0)))

/-- Automatically generated RD summary for bytecode block at pc 223. -/
theorem simpleAuction_block_223 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m226 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm226 : Holds mem 64 (wordBytes m226))
    (h : RD fork simpleAuctionBytecode msg g e0 223 (x0 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 194 (simpleAuction_block_223_stack (R := R) (m226 := m226)) (simpleAuction_block_223_memory (mem := mem) (x0 := x0) (m226 := m226)) rdata st (C + (39 + growCost mem [(m226, 32)])) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 223) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm226
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.dup2 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.mstoreW d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (32 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.add d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (194 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jump d11.head (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 194) rfl rfl)
  exact RD.normalizeCounters r12 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_223_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m226 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm226 : Holds mem 64 (wordBytes m226))
    (h : RD fork simpleAuctionBytecode msg g e0 223 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 194 (simpleAuction_block_223_stack (R := R) (m226 := m226)) (simpleAuction_block_223_memory (mem := mem) (x0 := x0) (m226 := m226)) rdata st C' := by
  exact RD.pack (simpleAuction_block_223 hF hstack hm226 h)

/-- Final stack for bytecode block summary `simpleAuction_block_239_taken`. -/
abbrev simpleAuction_block_239_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 239. -/
theorem simpleAuction_block_239_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 239 R mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 250 (simpleAuction_block_239_taken_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 239) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (250 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 250) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_239_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 239 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 250 (simpleAuction_block_239_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_239_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `simpleAuction_block_239_fallthrough`. -/
abbrev simpleAuction_block_239_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 239. -/
theorem simpleAuction_block_239_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 239 R mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 247 (simpleAuction_block_239_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 239) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (250 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_239_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 239 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 247 (simpleAuction_block_239_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_239_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 247. -/
theorem simpleAuction_block_247 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 247 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 239) rfl).drop 6 247 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `simpleAuction_block_250`. -/
abbrev simpleAuction_block_250_stack {msg : Message fork} {st : TransactionState} {R : List U256} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (1 : U256))) :: (260 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 250. -/
theorem simpleAuction_block_250 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 250 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork simpleAuctionBytecode msg g e0 260 (simpleAuction_block_250_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 250) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (260 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.push1 (1 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  obtain ⟨C1, hC1, r5⟩ := r4.sload d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.jump d6.head (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 260) rfl rfl)
  exact ⟨_, by omega, r7⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_250_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 250 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 260 (simpleAuction_block_250_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := simpleAuction_block_250 hF hstack h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `simpleAuction_block_260`. -/
abbrev simpleAuction_block_260_stack {R : List U256} {m263 : U256} : List U256 :=
  (((32 : U256) + m263) :: R)

/-- Final memory for bytecode block summary `simpleAuction_block_260`. -/
abbrev simpleAuction_block_260_memory {mem : ByteArray} {x0 : U256} {m263 : U256} : ByteArray :=
  (writeWord mem m263 x0)

/-- Automatically generated RD summary for bytecode block at pc 260. -/
theorem simpleAuction_block_260 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m263 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm263 : Holds mem 64 (wordBytes m263))
    (h : RD fork simpleAuctionBytecode msg g e0 260 (x0 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 194 (simpleAuction_block_260_stack (R := R) (m263 := m263)) (simpleAuction_block_260_memory (mem := mem) (x0 := x0) (m263 := m263)) rdata st (C + (33 + growCost mem [(m263, 32)])) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 260) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm263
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
  have r9 := r8.push2 (194 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jump d9.head (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 194) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_260_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m263 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm263 : Holds mem 64 (wordBytes m263))
    (h : RD fork simpleAuctionBytecode msg g e0 260 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 194 (simpleAuction_block_260_stack (R := R) (m263 := m263)) (simpleAuction_block_260_memory (mem := mem) (x0 := x0) (m263 := m263)) rdata st C' := by
  exact RD.pack (simpleAuction_block_260 hF hstack hm263 h)

/-- Final stack for bytecode block summary `simpleAuction_block_274_taken`. -/
abbrev simpleAuction_block_274_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 274. -/
theorem simpleAuction_block_274_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 274 R mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 285 (simpleAuction_block_274_taken_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 274) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (285 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 285) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_274_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 274 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 285 (simpleAuction_block_274_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_274_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `simpleAuction_block_274_fallthrough`. -/
abbrev simpleAuction_block_274_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 274. -/
theorem simpleAuction_block_274_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 274 R mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 282 (simpleAuction_block_274_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 274) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (285 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_274_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 274 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 282 (simpleAuction_block_274_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_274_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 282. -/
theorem simpleAuction_block_282 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 282 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 274) rfl).drop 6 282 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `simpleAuction_block_285`. -/
abbrev simpleAuction_block_285_stack {msg : Message fork} {st : TransactionState} {R : List U256} : List U256 :=
  ((bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) :: (174 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 285. -/
theorem simpleAuction_block_285 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 285 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork simpleAuctionBytecode msg g e0 174 (simpleAuction_block_285_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 285) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (2 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  obtain ⟨C1, hC1, r4⟩ := r3.sload d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (174 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (1 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (1 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push1 (160 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.shl d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.sub d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.and d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.dup2 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.jump d13.head (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 174) rfl rfl)
  exact ⟨_, by omega, r14⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_285_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 285 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 174 (simpleAuction_block_285_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := simpleAuction_block_285 hF hstack h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `simpleAuction_block_305_taken`. -/
abbrev simpleAuction_block_305_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 305. -/
theorem simpleAuction_block_305_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 305 R mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 316 (simpleAuction_block_305_taken_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 305) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (316 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 316) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_305_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 305 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 316 (simpleAuction_block_305_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_305_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `simpleAuction_block_305_fallthrough`. -/
abbrev simpleAuction_block_305_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 305. -/
theorem simpleAuction_block_305_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 305 R mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 313 (simpleAuction_block_305_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 305) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (316 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_305_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 305 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 313 (simpleAuction_block_305_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_305_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 313. -/
theorem simpleAuction_block_313 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 313 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 305) rfl).drop 6 313 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `simpleAuction_block_316`. -/
abbrev simpleAuction_block_316_stack {msg : Message fork} {st : TransactionState} {R : List U256} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (3 : U256))) :: (260 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 316. -/
theorem simpleAuction_block_316 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 316 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork simpleAuctionBytecode msg g e0 260 (simpleAuction_block_316_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 316) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (260 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.push1 (3 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  obtain ⟨C1, hC1, r5⟩ := r4.sload d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.jump d6.head (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 260) rfl rfl)
  exact ⟨_, by omega, r7⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_316_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 316 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 260 (simpleAuction_block_316_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := simpleAuction_block_316 hF hstack h
  exact ⟨C, h⟩

end SimpleAuction.RuntimeBlocks
