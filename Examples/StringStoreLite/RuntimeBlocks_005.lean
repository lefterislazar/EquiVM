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

/-- Automatically generated RD summary for bytecode block at pc 1507. -/
theorem ssl_block_1507_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (isZero (lessThan x2 x6)) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1507 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1536 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1507) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup7 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup4 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.lt d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (1536 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1536) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1507_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (isZero (lessThan x2 x6)) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1507 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1536 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C' := by
  exact RD.pack (ssl_block_1507_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 1507. -/
theorem ssl_block_1507_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (isZero (lessThan x2 x6)) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1507 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1516 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1507) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup7 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup4 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.lt d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (1536 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1507_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (isZero (lessThan x2 x6)) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1507 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1516 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C' := by
  exact RD.pack (ssl_block_1507_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_1516`. -/
abbrev ssl_block_1516_stack {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {x5 : U256} {x6 : U256} {x7 : U256} {x8 : U256} {R : List U256} {m1519 : U256} : List U256 :=
  (m1519 :: (bitwiseAnd x6 (31 : U256)) :: (1532 : U256) :: m1519 :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1516. -/
theorem ssl_block_1516 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : U256} {R : List U256} {m1519 : U256}
    (hstack : R.length + 14 ≤ 1024)
    (hm1519 : Holds mem (x8 + x4).toNat (wordBytes m1519))
    (h : RD fork stringStoreLiteBytecode msg g e0 1516 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1295 (ssl_block_1516_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R) (m1519 := m1519)) mem rdata st (C + (38)) := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1507) rfl).drop 7 1516 rfl
  have r1 := r0.dup5 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup10 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.add d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.mloadHolds d3.head hm1519
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (1532 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.push1 (31 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup10 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.and d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.dup3 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (1295 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jump d10.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1295) rfl rfl)
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1516_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : U256} {R : List U256} {m1519 : U256}
    (hstack : R.length + 14 ≤ 1024)
    (hm1519 : Holds mem (x8 + x4).toNat (wordBytes m1519))
    (h : RD fork stringStoreLiteBytecode msg g e0 1516 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1295 (ssl_block_1516_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R) (m1519 := m1519)) mem rdata st C' := by
  exact RD.pack (ssl_block_1516 hF hstack hm1519 h)

/-- Final stack for bytecode block summary `ssl_block_1532`. -/
abbrev ssl_block_1532_stack {x2 : U256} {x3 : U256} {R : List U256} : List U256 :=
  (x2 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1532. -/
theorem ssl_block_1532 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (h : RD fork stringStoreLiteBytecode msg g e0 1532 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork stringStoreLiteBytecode msg g e0 1536 (ssl_block_1532_stack (x2 := x2) (x3 := x3) (R := R)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x3) x0) C' := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1532) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup4 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sstore d2.head hstatic
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  exact ⟨_, by omega, r4⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1532_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (h : RD fork stringStoreLiteBytecode msg g e0 1532 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1536 (ssl_block_1532_stack (x2 := x2) (x3 := x3) (R := R)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x3) x0) C' := by
  obtain ⟨C, -, h⟩ := ssl_block_1532 hF hstack hstatic h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ssl_block_1536`. -/
abbrev ssl_block_1536_stack {x3 : U256} {x4 : U256} {x5 : U256} {x6 : U256} {x7 : U256} {R : List U256} : List U256 :=
  (x3 :: x4 :: x5 :: x6 :: x7 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1536. -/
theorem ssl_block_1536 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 : U256} {R : List U256}
    (hstack : R.length + 11 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (h : RD fork stringStoreLiteBytecode msg g e0 1536 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork stringStoreLiteBytecode msg g e0 1549 (ssl_block_1536_stack (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x7) ((x6 * (2 : U256)) + (1 : U256))) C' := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1536) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (2 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup9 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.mul d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.dup9 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  obtain ⟨C1, hC1, r8⟩ := r7.sstore d7.head hstatic
  have d8 := d7.next 1 rfl
  have r9 := r8.pop d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.pop d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.pop d10.head
  exact ⟨_, by omega, r11⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1536_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 : U256} {R : List U256}
    (hstack : R.length + 11 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (h : RD fork stringStoreLiteBytecode msg g e0 1536 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1549 (ssl_block_1536_stack (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x7) ((x6 * (2 : U256)) + (1 : U256))) C' := by
  obtain ⟨C, -, h⟩ := ssl_block_1536 hF hstack hstatic h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ssl_block_1549`. -/
abbrev ssl_block_1549_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1549. -/
theorem ssl_block_1549 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x6.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 1549 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 x6.toNat (ssl_block_1549_stack (R := R)) mem rdata st (C + (21)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1549) rfl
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
  have r7 := r6.pop d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.jump d7.head hvalid
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1549_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x6.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 1549 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 x6.toNat (ssl_block_1549_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1549 hF hvalid h)

/-- Automatically generated RD summary for bytecode block at pc 1557. -/
theorem ssl_block_1557 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork stringStoreLiteBytecode msg g e0 1557 R mem rdata st C)
    : RDinvalid fork msg e0 := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1549) rfl).drop 8 1557 rfl
  exact RD.invalid r0 d0.data.fst d0.data.snd

end Examples.StringStoreLite.RuntimeBlocks
