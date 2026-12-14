import Reasoning.Reach
import Reasoning.Memory
import Reasoning.JumpDest
import Examples.BlindAuction.Bytecode

namespace BlindAuction.RuntimeBlocks

open EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `blindAuction_block_387_fallthrough`. -/
abbrev blindAuction_block_387_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 387. -/
theorem blindAuction_block_387_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 387 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 395 (blindAuction_block_387_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 387) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (398 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_387_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 387 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 395 (blindAuction_block_387_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_387_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 395. -/
theorem blindAuction_block_395 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 395 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 387) rfl).drop 6 395 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `blindAuction_block_398`. -/
abbrev blindAuction_block_398_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((4 : U256) :: (BitVec.ofNat 256 msg.data.size) :: (413 : U256) :: (276 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 398. -/
theorem blindAuction_block_398 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 398 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1785 (blindAuction_block_398_stack (msg := msg) (R := R)) mem rdata st (C + (25)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 398) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (276 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.push2 (413 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.calldatasize d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (4 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.push2 (1785 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1785) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_398_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 398 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1785 (blindAuction_block_398_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_398 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 413. -/
theorem blindAuction_block_413 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 413 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 887 R mem rdata st (C + (12)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 413) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (887 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 887) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_413_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 413 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 887 R mem rdata st C' := by
  exact RD.pack (blindAuction_block_413 hF hstack h)

/-- Final stack for bytecode block summary `blindAuction_block_418_taken`. -/
abbrev blindAuction_block_418_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 418. -/
theorem blindAuction_block_418_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 418 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 429 (blindAuction_block_418_taken_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 418) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (429 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 429) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_418_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 418 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 429 (blindAuction_block_418_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_418_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_418_fallthrough`. -/
abbrev blindAuction_block_418_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 418. -/
theorem blindAuction_block_418_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 418 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 426 (blindAuction_block_418_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 418) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (429 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_418_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 418 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 426 (blindAuction_block_418_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_418_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 426. -/
theorem blindAuction_block_426 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 426 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 418) rfl).drop 6 426 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `blindAuction_block_429`. -/
abbrev blindAuction_block_429_stack {msg : Message fork} {st : TransactionState} {R : List U256} : List U256 :=
  ((bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256)))) :: (308 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 429. -/
theorem blindAuction_block_429 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 429 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 308 (blindAuction_block_429_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 429) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (5 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  obtain ⟨C1, hC1, r4⟩ := r3.sload d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (308 : U256) d4.head d4.data (by rd_ov)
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
  have r14 := r13.jump d13.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 308) rfl rfl)
  exact ⟨_, by omega, r14⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_429_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 429 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 308 (blindAuction_block_429_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_429 hF hstack h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_449`. -/
abbrev blindAuction_block_449_stack {msg : Message fork} {R : List U256} : List U256 :=
  ((4 : U256) :: (BitVec.ofNat 256 msg.data.size) :: (463 : U256) :: (276 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 449. -/
theorem blindAuction_block_449 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 449 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1944 (blindAuction_block_449_stack (msg := msg) (R := R)) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 449) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (276 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (463 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.calldatasize d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (4 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push2 (1944 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1944) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_449_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 449 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1944 (blindAuction_block_449_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_449 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 463. -/
theorem blindAuction_block_463 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 463 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1426 R mem rdata st (C + (12)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 463) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (1426 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1426) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_463_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 463 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1426 R mem rdata st C' := by
  exact RD.pack (blindAuction_block_463 hF hstack h)

/-- Final stack for bytecode block summary `blindAuction_block_468_taken`. -/
abbrev blindAuction_block_468_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 468. -/
theorem blindAuction_block_468_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 468 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 479 (blindAuction_block_468_taken_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 468) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (479 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 479) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_468_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 468 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 479 (blindAuction_block_468_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_468_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_468_fallthrough`. -/
abbrev blindAuction_block_468_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 468. -/
theorem blindAuction_block_468_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 468 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 476 (blindAuction_block_468_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 468) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (479 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_468_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 468 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 476 (blindAuction_block_468_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_468_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 476. -/
theorem blindAuction_block_476 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 476 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 468) rfl).drop 6 476 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `blindAuction_block_479`. -/
abbrev blindAuction_block_479_stack {msg : Message fork} {st : TransactionState} {R : List U256} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256))) :: (373 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 479. -/
theorem blindAuction_block_479 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 479 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 373 (blindAuction_block_479_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 479) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (373 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.push1 (2 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  obtain ⟨C1, hC1, r5⟩ := r4.sload d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.jump d6.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 373) rfl rfl)
  exact ⟨_, by omega, r7⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_479_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 479 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 373 (blindAuction_block_479_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_479 hF hstack h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_489_taken`. -/
abbrev blindAuction_block_489_taken_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 489. -/
theorem blindAuction_block_489_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 489 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 500 (blindAuction_block_489_taken_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 489) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (500 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 500) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_489_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 489 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 500 (blindAuction_block_489_taken_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_489_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_489_fallthrough`. -/
abbrev blindAuction_block_489_fallthrough_stack {msg : Message fork} {R : List U256} : List U256 :=
  (msg.value :: R)

/-- Automatically generated RD summary for bytecode block at pc 489. -/
theorem blindAuction_block_489_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 489 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 497 (blindAuction_block_489_fallthrough_stack (msg := msg) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 489) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (500 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_489_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero msg.value) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 489 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 497 (blindAuction_block_489_fallthrough_stack (msg := msg) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_489_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 497. -/
theorem blindAuction_block_497 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 497 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 489) rfl).drop 6 497 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `blindAuction_block_500`. -/
abbrev blindAuction_block_500_stack {msg : Message fork} {st : TransactionState} {R : List U256} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (6 : U256))) :: (373 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 500. -/
theorem blindAuction_block_500 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 500 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 373 (blindAuction_block_500_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 500) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (373 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.push1 (6 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  obtain ⟨C1, hC1, r5⟩ := r4.sload d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.jump d6.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 373) rfl rfl)
  exact ⟨_, by omega, r7⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_500_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 500 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 373 (blindAuction_block_500_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_500 hF hstack h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_510_taken`. -/
abbrev blindAuction_block_510_taken_stack {x0 : U256} {x1 : U256} {R : List U256} {kb522 : ByteArray} : List U256 :=
  (x0 :: (keccak kb522) :: x0 :: x1 :: R)

/-- Final memory for bytecode block summary `blindAuction_block_510_taken`. -/
abbrev blindAuction_block_510_taken_memory {mem : ByteArray} {x1 : U256} : ByteArray :=
  (writeWord (writeWord mem (32 : U256) (4 : U256)) (0 : U256) x1)

/-- Automatically generated RD summary for bytecode block at pc 510. -/
theorem blindAuction_block_510_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb522 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hk522 : Holds (writeWord (writeWord mem (32 : U256) (4 : U256)) (0 : U256) x1) 0 kb522)
    (hks522 : kb522.size = 64)
    (hcond : (lessThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb522)))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 510 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 535 (blindAuction_block_510_taken_stack (x0 := x0) (x1 := x1) (R := R) (kb522 := kb522)) (blindAuction_block_510_taken_memory (mem := mem) (x1 := x1)) rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 510) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (4 : U256) d1.head d1.data (by rd_ov)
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
  have r10 := r9.keccakHolds d9.head hk522 hks522 rfl
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup2 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  obtain ⟨C1, hC1, r13⟩ := r12.sload d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup2 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.lt d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (535 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jumpiT d16.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 535) rfl rfl)
  exact ⟨_, by omega, r17⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_510_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb522 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hk522 : Holds (writeWord (writeWord mem (32 : U256) (4 : U256)) (0 : U256) x1) 0 kb522)
    (hks522 : kb522.size = 64)
    (hcond : (lessThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb522)))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 510 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 535 (blindAuction_block_510_taken_stack (x0 := x0) (x1 := x1) (R := R) (kb522 := kb522)) (blindAuction_block_510_taken_memory (mem := mem) (x1 := x1)) rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_510_taken hF hstack hk522 hks522 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_510_fallthrough`. -/
abbrev blindAuction_block_510_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} {kb522 : ByteArray} : List U256 :=
  (x0 :: (keccak kb522) :: x0 :: x1 :: R)

/-- Final memory for bytecode block summary `blindAuction_block_510_fallthrough`. -/
abbrev blindAuction_block_510_fallthrough_memory {mem : ByteArray} {x1 : U256} : ByteArray :=
  (writeWord (writeWord mem (32 : U256) (4 : U256)) (0 : U256) x1)

/-- Automatically generated RD summary for bytecode block at pc 510. -/
theorem blindAuction_block_510_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb522 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hk522 : Holds (writeWord (writeWord mem (32 : U256) (4 : U256)) (0 : U256) x1) 0 kb522)
    (hks522 : kb522.size = 64)
    (hcond : (lessThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb522)))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 510 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 532 (blindAuction_block_510_fallthrough_stack (x0 := x0) (x1 := x1) (R := R) (kb522 := kb522)) (blindAuction_block_510_fallthrough_memory (mem := mem) (x1 := x1)) rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 510) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (4 : U256) d1.head d1.data (by rd_ov)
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
  have r10 := r9.keccakHolds d9.head hk522 hks522 rfl
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup2 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  obtain ⟨C1, hC1, r13⟩ := r12.sload d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup2 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.lt d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (535 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jumpiNT d16.head hcond
  exact ⟨_, by omega, r17⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_510_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb522 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hk522 : Holds (writeWord (writeWord mem (32 : U256) (4 : U256)) (0 : U256) x1) 0 kb522)
    (hks522 : kb522.size = 64)
    (hcond : (lessThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb522)))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 510 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 532 (blindAuction_block_510_fallthrough_stack (x0 := x0) (x1 := x1) (R := R) (kb522 := kb522)) (blindAuction_block_510_fallthrough_memory (mem := mem) (x1 := x1)) rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_510_fallthrough hF hstack hk522 hks522 hcond h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 532. -/
theorem blindAuction_block_532 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 532 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 510) rfl).drop 17 532 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `blindAuction_block_535`. -/
abbrev blindAuction_block_535_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {x4 : U256} {R : List U256} {kb544 : ByteArray} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (((x0 * (2 : U256)) + (keccak kb544)) + (1 : U256)))) :: (st.getStorage msg.currentTarget (U256.toBeBytes ((x0 * (2 : U256)) + (keccak kb544)))) :: x4 :: R)

/-- Final memory for bytecode block summary `blindAuction_block_535`. -/
abbrev blindAuction_block_535_memory {mem : ByteArray} {x1 : U256} : ByteArray :=
  (writeWord mem (0 : U256) x1)

/-- Automatically generated RD summary for bytecode block at pc 535. -/
theorem blindAuction_block_535 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256} {kb544 : ByteArray}
    (hstack : R.length + 7 ≤ 1024)
    (hk544 : Holds (writeWord mem (0 : U256) x1) 0 kb544)
    (hks544 : kb544.size = 32)
    (hvalid : isValidJumpDest (validJumpDestinations blindAuctionBytecode) x4.toNat = true)
    (h : RD fork blindAuctionBytecode msg g e0 535 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 x4.toNat (blindAuction_block_535_stack (msg := msg) (st := st) (x0 := x0) (x4 := x4) (R := R) (kb544 := kb544)) (blindAuction_block_535_memory (mem := mem) (x1 := x1)) rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 535) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.mstoreW d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (32 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.swap1 d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.swap2 d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.keccakHolds d8.head hk544 hks544 rfl
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (2 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.swap1 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.swap2 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.mul d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.add d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.dup1 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  obtain ⟨C1, hC1, r16⟩ := r15.sload d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (1 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.swap1 d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.swap2 d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.add d19.head
  have d20 := d19.next 1 rfl
  obtain ⟨C2, hC2, r21⟩ := r20.sload d20.head (by rd_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.swap1 d21.head
  have d22 := d21.next 1 rfl
  have r23 := r22.swap3 d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.pop d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.swap1 d24.head
  have d25 := d24.next 1 rfl
  have r26 := r25.pop d25.head
  have d26 := d25.next 1 rfl
  have r27 := r26.dup3 d26.head (by rd_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.jump d27.head hvalid
  exact ⟨_, by omega, r28⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_535_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256} {kb544 : ByteArray}
    (hstack : R.length + 7 ≤ 1024)
    (hk544 : Holds (writeWord mem (0 : U256) x1) 0 kb544)
    (hks544 : kb544.size = 32)
    (hvalid : isValidJumpDest (validJumpDestinations blindAuctionBytecode) x4.toNat = true)
    (h : RD fork blindAuctionBytecode msg g e0 535 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 x4.toNat (blindAuction_block_535_stack (msg := msg) (st := st) (x0 := x0) (x4 := x4) (R := R) (kb544 := kb544)) (blindAuction_block_535_memory (mem := mem) (x1 := x1)) rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_535 hF hstack hk544 hks544 hvalid h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_566_taken`. -/
abbrev blindAuction_block_566_taken_stack {msg : Message fork} {st : TransactionState} {R : List U256} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 566. -/
theorem blindAuction_block_566_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (greaterThan msg.blockEnv.timestamp (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 566 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 609 (blindAuction_block_566_taken_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 566) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (2 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.timestamp d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.gt d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (609 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 609) rfl rfl)
  exact ⟨_, by omega, r8⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_566_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (greaterThan msg.blockEnv.timestamp (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 566 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 609 (blindAuction_block_566_taken_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_566_taken hF hstack hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_566_fallthrough`. -/
abbrev blindAuction_block_566_fallthrough_stack {msg : Message fork} {st : TransactionState} {R : List U256} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 566. -/
theorem blindAuction_block_566_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (greaterThan msg.blockEnv.timestamp (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 566 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 577 (blindAuction_block_566_fallthrough_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 566) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (2 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.timestamp d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.gt d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (609 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond
  exact ⟨_, by omega, r8⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_566_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (greaterThan msg.blockEnv.timestamp (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 566 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 577 (blindAuction_block_566_fallthrough_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_566_fallthrough hF hstack hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_577`. -/
abbrev blindAuction_block_577_stack {x0 : U256} {R : List U256} {m579 : U256} : List U256 :=
  (((36 : U256) + m579) :: x0 :: R)

/-- Final memory for bytecode block summary `blindAuction_block_577`. -/
abbrev blindAuction_block_577_memory {mem : ByteArray} {x0 : U256} {m579 : U256} : ByteArray :=
  (writeWord (writeWord mem m579 (bitwiseShl (226 : U256) (177039561 : U256))) (m579 + (4 : U256)) x0)

/-- Automatically generated RD summary for bytecode block at pc 577. -/
theorem blindAuction_block_577 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m579 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm579 : Holds mem 64 (wordBytes m579))
    (h : RD fork blindAuctionBytecode msg g e0 577 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 600 (blindAuction_block_577_stack (x0 := x0) (R := R) (m579 := m579)) (blindAuction_block_577_memory (mem := mem) (x0 := x0) (m579 := m579)) rdata st (C + (45 + growCost mem [(m579, 32)] + growCost (writeWord mem m579 (bitwiseShl (226 : U256) (177039561 : U256))) [((m579 + (4 : U256)), 32)])) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 566) rfl).drop 8 577 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mloadHolds d1.head hm579
  have d2 := d1.next 1 rfl
  have r3 := r2.push4 (177039561 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 5 rfl
  have r4 := r3.push1 (226 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (4 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup2 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup3 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap1 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.mstoreW d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (36 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.add d14.head
  exact RD.normalizeCounters r15 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_577_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m579 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm579 : Holds mem 64 (wordBytes m579))
    (h : RD fork blindAuctionBytecode msg g e0 577 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 600 (blindAuction_block_577_stack (x0 := x0) (R := R) (m579 := m579)) (blindAuction_block_577_memory (mem := mem) (x0 := x0) (m579 := m579)) rdata st C' := by
  exact RD.pack (blindAuction_block_577 hF hstack hm579 h)

/-- Automatically generated RD summary for bytecode block at pc 600. -/
theorem blindAuction_block_600 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m603 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm603 : Holds mem 64 (wordBytes m603))
    (h : RD fork blindAuctionBytecode msg g e0 600 (x0 :: R) mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 600) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm603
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

/-- Automatically generated RD summary for bytecode block at pc 609. -/
theorem blindAuction_block_609_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (isZero (bitwiseAnd (255 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (3 : U256))))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 609 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 645 R mem rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 609) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (3 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (255 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.and d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (645 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 645) rfl rfl)
  exact ⟨_, by omega, r8⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_609_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (isZero (bitwiseAnd (255 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (3 : U256))))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 609 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 645 R mem rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_609_taken hF hstack hcond h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 609. -/
theorem blindAuction_block_609_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (isZero (bitwiseAnd (255 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (3 : U256))))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 609 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 621 R mem rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 609) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (3 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (255 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.and d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (645 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond
  exact ⟨_, by omega, r8⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_609_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (isZero (bitwiseAnd (255 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (3 : U256))))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 609 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 621 R mem rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_609_fallthrough hF hstack hcond h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 621. -/
theorem blindAuction_block_621 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m623 m639 : U256}
    (hstack : R.length + 3 ≤ 1024)
    (hm623 : Holds mem 64 (wordBytes m623))
    (hm639 : Holds (writeWord mem m623 (bitwiseShl (227 : U256) (205126559 : U256))) 64 (wordBytes m639))
    (h : RD fork blindAuctionBytecode msg g e0 621 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 609) rfl).drop 8 621 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mloadHolds d1.head hm623
  have d2 := d1.next 1 rfl
  have r3 := r2.push4 (205126559 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 5 rfl
  have r4 := r3.push1 (227 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (4 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.add d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (64 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.mloadHolds d10.head hm639
  have d11 := d10.next 1 rfl
  have r12 := r11.dup1 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap2 d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.sub d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head
  have d15 := d14.next 1 rfl
  exact RD.genRev r15 d15.head

/-- Final stack for bytecode block summary `blindAuction_block_645`. -/
abbrev blindAuction_block_645_stack {msg : Message fork} {st : TransactionState} {R : List U256} {m741 : U256} : List U256 :=
  (m741 :: ((sstoreState st msg.currentTarget (U256.toBeBytes (3 : U256)) (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (3 : U256)))))).getStorage msg.currentTarget (U256.toBeBytes (6 : U256))) :: (bitwiseAnd ((sstoreState st msg.currentTarget (U256.toBeBytes (3 : U256)) (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (3 : U256)))))).getStorage msg.currentTarget (U256.toBeBytes (0 : U256))) ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))) :: (0 : U256) :: R)

/-- Final memory for bytecode block summary `blindAuction_block_645`. -/
abbrev blindAuction_block_645_memory {msg : Message fork} {mem : ByteArray} {st : TransactionState} {m655 : U256} {m714 : U256} : ByteArray :=
  (grow (writeWord (writeWord mem m655 (bitwiseAnd (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256))) ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) (m655 + (32 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (6 : U256)))) [(m714, ((m655 + (64 : U256)) - m714))])

/-- Automatically generated RD summary for bytecode block at pc 645. -/
theorem blindAuction_block_645 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m655 m714 m741 : U256}
    (hstack : R.length + 7 ≤ 1024)
    (hm655 : Holds mem 64 (wordBytes m655))
    (hm714 : Holds (writeWord (writeWord mem m655 (bitwiseAnd (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256))) ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) (m655 + (32 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (6 : U256)))) 64 (wordBytes m714))
    (hstatic : msg.isStatic = false)
    (hm741 : Holds (grow (writeWord (writeWord mem m655 (bitwiseAnd (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256))) ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) (m655 + (32 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (6 : U256)))) [(m714, ((m655 + (64 : U256)) - m714))]) 64 (wordBytes m741))
    (h : RD fork blindAuctionBytecode msg g e0 645 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 754 (blindAuction_block_645_stack (msg := msg) (st := st) (R := R) (m741 := m741)) (blindAuction_block_645_memory (msg := msg) (mem := mem) (st := st) (m655 := m655) (m714 := m714)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes (3 : U256)) (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (3 : U256)))))) C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 645) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (5 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (6 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  obtain ⟨C2, hC2, r5⟩ := r4.sload d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (64 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup1 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.mloadHolds d7.head hm655
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (1 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.push1 (1 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.push1 (160 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.shl d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.sub d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.swap4 d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.and d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.dup4 d16.head (by rd_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.mstoreW d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (32 : U256) d18.head d18.data (by rd_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.dup4 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.add d20.head
  have d21 := d20.next 1 rfl
  have r22 := r21.swap2 d21.head
  have d22 := d21.next 1 rfl
  have r23 := r22.swap1 d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.swap2 d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.mstoreW d24.head
  have d25 := d24.next 1 rfl
  have r26 := r25.push32 (0xdaec4582d5d9595688c8c98545fdd1c696d41c6aeaeb636737e84ed2f5c00eda : U256) d25.head d25.data (by rd_ov)
  have d26 := d25.next 33 rfl
  have r27 := r26.swap2 d26.head
  have d27 := d26.next 1 rfl
  have r28 := r27.add d27.head
  have d28 := d27.next 1 rfl
  have r29 := r28.push1 (64 : U256) d28.head d28.data (by rd_ov)
  have d29 := d28.next 2 rfl
  have r30 := r29.mloadHolds d29.head hm714
  have d30 := d29.next 1 rfl
  have r31 := r30.dup1 d30.head (by rd_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.swap2 d31.head
  have d32 := d31.next 1 rfl
  have r33 := r32.sub d32.head
  have d33 := d32.next 1 rfl
  have r34 := r33.swap1 d33.head
  have d34 := d33.next 1 rfl
  have r35 := r34.log1 d34.head hstatic
  have d35 := d34.next 1 rfl
  have r36 := r35.push1 (3 : U256) d35.head d35.data (by rd_ov)
  have d36 := d35.next 2 rfl
  have r37 := r36.dup1 d36.head (by rd_ov)
  have d37 := d36.next 1 rfl
  obtain ⟨C3, hC3, r38⟩ := r37.sload d37.head (by rd_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.push1 (255 : U256) d38.head d38.data (by rd_ov)
  have d39 := d38.next 2 rfl
  have r40 := r39.not d39.head
  have d40 := d39.next 1 rfl
  have r41 := r40.and d40.head
  have d41 := d40.next 1 rfl
  have r42 := r41.push1 (1 : U256) d41.head d41.data (by rd_ov)
  have d42 := d41.next 2 rfl
  have r43 := r42.or d42.head
  have d43 := d42.next 1 rfl
  have r44 := r43.swap1 d43.head
  have d44 := d43.next 1 rfl
  obtain ⟨C4, hC4, r45⟩ := r44.sstore d44.head hstatic
  have d45 := d44.next 1 rfl
  have r46 := r45.push0 d45.head (by rd_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.dup1 d46.head (by rd_ov)
  have d47 := d46.next 1 rfl
  obtain ⟨C5, hC5, r48⟩ := r47.sload d47.head (by rd_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.push1 (6 : U256) d48.head d48.data (by rd_ov)
  have d49 := d48.next 2 rfl
  obtain ⟨C6, hC6, r50⟩ := r49.sload d49.head (by rd_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.push1 (64 : U256) d50.head d50.data (by rd_ov)
  have d51 := d50.next 2 rfl
  have r52 := r51.mloadHolds d51.head hm741
  have d52 := d51.next 1 rfl
  have r53 := r52.push1 (1 : U256) d52.head d52.data (by rd_ov)
  have d53 := d52.next 2 rfl
  have r54 := r53.push1 (1 : U256) d53.head d53.data (by rd_ov)
  have d54 := d53.next 2 rfl
  have r55 := r54.push1 (160 : U256) d54.head d54.data (by rd_ov)
  have d55 := d54.next 2 rfl
  have r56 := r55.shl d55.head
  have d56 := d55.next 1 rfl
  have r57 := r56.sub d56.head
  have d57 := d56.next 1 rfl
  have r58 := r57.swap1 d57.head
  have d58 := d57.next 1 rfl
  have r59 := r58.swap3 d58.head
  have d59 := d58.next 1 rfl
  have r60 := r59.and d59.head
  have d60 := d59.next 1 rfl
  have r61 := r60.swap2 d60.head
  exact ⟨_, by omega, r61⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_645_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m655 m714 m741 : U256}
    (hstack : R.length + 7 ≤ 1024)
    (hm655 : Holds mem 64 (wordBytes m655))
    (hm714 : Holds (writeWord (writeWord mem m655 (bitwiseAnd (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256))) ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) (m655 + (32 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (6 : U256)))) 64 (wordBytes m714))
    (hstatic : msg.isStatic = false)
    (hm741 : Holds (grow (writeWord (writeWord mem m655 (bitwiseAnd (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256))) ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) (m655 + (32 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (6 : U256)))) [(m714, ((m655 + (64 : U256)) - m714))]) 64 (wordBytes m741))
    (h : RD fork blindAuctionBytecode msg g e0 645 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 754 (blindAuction_block_645_stack (msg := msg) (st := st) (R := R) (m741 := m741)) (blindAuction_block_645_memory (msg := msg) (mem := mem) (st := st) (m655 := m655) (m714 := m714)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes (3 : U256)) (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (3 : U256)))))) C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_645 hF hstack hm655 hm714 hstatic hm741 h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_754`. -/
abbrev blindAuction_block_754_stack {g : Nat} {C : Nat} {x0 : U256} {x1 : U256} {x2 : U256} {R : List U256} {m758 : U256} : List U256 :=
  ((BitVec.ofNat 256 (g - (C + (27) + 2))) :: x2 :: x1 :: m758 :: (x0 - m758) :: m758 :: (0 : U256) :: x0 :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 754. -/
theorem blindAuction_block_754 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256} {m758 : U256}
    (hstack : R.length + 10 ≤ 1024)
    (hm758 : Holds mem 64 (wordBytes m758))
    (h : RD fork blindAuctionBytecode msg g e0 754 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 766 (blindAuction_block_754_stack (g := g) (C := C) (x0 := x0) (x1 := x1) (x2 := x2) (R := R) (m758 := m758)) mem rdata st (C + (29)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 754) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (64 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.mloadHolds d3.head hm758
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup4 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.sub d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup6 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup8 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := (RD.normalizeCounters (C' := C + (27)) r10 (by omega)).gas d10.head (by rd_ov)
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_754_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256} {m758 : U256}
    (hstack : R.length + 10 ≤ 1024)
    (hm758 : Holds mem 64 (wordBytes m758))
    (h : RD fork blindAuctionBytecode msg g e0 754 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 766 (blindAuction_block_754_stack (g := g) (C := C) (x0 := x0) (x1 := x1) (x2 := x2) (R := R) (m758 := m758)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_754 hF hstack hm758 h)

/- Unsupported instruction boundary at pc 766: call (0xf1). No RD transition is asserted. Summaries resume at pc 767 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `blindAuction_block_767_taken`. -/
abbrev blindAuction_block_767_taken_stack {rdata : ByteArray} {x0 : U256} {R : List U256} : List U256 :=
  ((BitVec.ofNat 256 rdata.size) :: (BitVec.ofNat 256 rdata.size) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 767. -/
theorem blindAuction_block_767_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (equal (BitVec.ofNat 256 rdata.size) (0 : U256)) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 767 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 812 (blindAuction_block_767_taken_stack (rdata := rdata) (x0 := x0) (R := R)) mem rdata st (C + (35)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 754) rfl).drop 12 767 rfl
  have r1 := r0.swap3 d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.returndatasize d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.eq d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (812 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiT d10.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 812) rfl rfl)
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_767_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (equal (BitVec.ofNat 256 rdata.size) (0 : U256)) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 767 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 812 (blindAuction_block_767_taken_stack (rdata := rdata) (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_767_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_767_fallthrough`. -/
abbrev blindAuction_block_767_fallthrough_stack {rdata : ByteArray} {x0 : U256} {R : List U256} : List U256 :=
  ((BitVec.ofNat 256 rdata.size) :: (BitVec.ofNat 256 rdata.size) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 767. -/
theorem blindAuction_block_767_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (equal (BitVec.ofNat 256 rdata.size) (0 : U256)) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 767 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 780 (blindAuction_block_767_fallthrough_stack (rdata := rdata) (x0 := x0) (R := R)) mem rdata st (C + (35)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 754) rfl).drop 12 767 rfl
  have r1 := r0.swap3 d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.returndatasize d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.eq d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (812 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiNT d10.head hcond
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_767_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (equal (BitVec.ofNat 256 rdata.size) (0 : U256)) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 767 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 780 (blindAuction_block_767_fallthrough_stack (rdata := rdata) (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_767_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_780`. -/
abbrev blindAuction_block_780_stack {x0 : U256} {R : List U256} {m782 : U256} : List U256 :=
  (x0 :: m782 :: R)

/-- Final memory for bytecode block summary `blindAuction_block_780`. -/
abbrev blindAuction_block_780_memory {mem : ByteArray} {rdata : ByteArray} {m782 : U256} : ByteArray :=
  (memoryWrite (grow (writeWord (writeWord mem (64 : U256) (m782 + (bitwiseAnd ((BitVec.ofNat 256 rdata.size) + (63 : U256)) (bitwiseNot (31 : U256))))) m782 (BitVec.ofNat 256 rdata.size)) [((m782 + (32 : U256)), (BitVec.ofNat 256 rdata.size))]) (m782 + (32 : U256)).toNat (memoryReadBytes rdata 0 (BitVec.ofNat 256 rdata.size).toNat))

/-- Automatically generated RD summary for bytecode block at pc 780. -/
theorem blindAuction_block_780 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {m782 : U256}
    (hstack : R.length + 6 ≤ 1024)
    (hm782 : Holds mem 64 (wordBytes m782))
    (hguard807 : 0 + (BitVec.ofNat 256 rdata.size).toNat ≤ rdata.size)
    (h : RD fork blindAuctionBytecode msg g e0 780 (x0 :: x1 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 817 (blindAuction_block_780_stack (x0 := x0) (R := R) (m782 := m782)) (blindAuction_block_780_memory (mem := mem) (rdata := rdata) (m782 := m782)) rdata st (C + (75 + growCost mem [((64 : U256), 32)] + growCost (writeWord mem (64 : U256) (m782 + (bitwiseAnd ((BitVec.ofNat 256 rdata.size) + (63 : U256)) (bitwiseNot (31 : U256))))) [(m782, 32)] + 3 * wordCount (BitVec.ofNat 256 rdata.size).toNat + growCost (writeWord (writeWord mem (64 : U256) (m782 + (bitwiseAnd ((BitVec.ofNat 256 rdata.size) + (63 : U256)) (bitwiseNot (31 : U256))))) m782 (BitVec.ofNat 256 rdata.size)) [((m782 + (32 : U256)), (BitVec.ofNat 256 rdata.size))])) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 754) rfl).drop 23 780 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mloadHolds d1.head hm782
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (31 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.not d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (63 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.returndatasize d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.add d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.and d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup3 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.add d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (64 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.mstoreW d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.returndatasize d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup3 d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.mstoreW d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.returndatasize d17.head (by rd_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push0 d18.head (by rd_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push1 (32 : U256) d19.head d19.data (by rd_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.dup5 d20.head (by rd_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.add d21.head
  have d22 := d21.next 1 rfl
  have r23 := RD.genReturndatacopy r22 d22.head hguard807
  have d23 := d22.next 1 rfl
  have r24 := r23.push2 (817 : U256) d23.head d23.data (by rd_ov)
  have d24 := d23.next 3 rfl
  have r25 := r24.jump d24.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 817) rfl rfl)
  exact RD.normalizeCounters r25 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_780_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {m782 : U256}
    (hstack : R.length + 6 ≤ 1024)
    (hm782 : Holds mem 64 (wordBytes m782))
    (hguard807 : 0 + (BitVec.ofNat 256 rdata.size).toNat ≤ rdata.size)
    (h : RD fork blindAuctionBytecode msg g e0 780 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 817 (blindAuction_block_780_stack (x0 := x0) (R := R) (m782 := m782)) (blindAuction_block_780_memory (mem := mem) (rdata := rdata) (m782 := m782)) rdata st C' := by
  exact RD.pack (blindAuction_block_780 hF hstack hm782 hguard807 h)

/-- Final stack for bytecode block summary `blindAuction_block_812`. -/
abbrev blindAuction_block_812_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (96 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 812. -/
theorem blindAuction_block_812 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 812 (x0 :: x1 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 817 (blindAuction_block_812_stack (x0 := x0) (R := R)) mem rdata st (C + (9)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 812) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (96 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.swap2 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  exact RD.normalizeCounters r4 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_812_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 812 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 817 (blindAuction_block_812_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_812 hF hstack h)

/-- Final stack for bytecode block summary `blindAuction_block_817_taken`. -/
abbrev blindAuction_block_817_taken_stack {x2 : U256} {R : List U256} : List U256 :=
  (x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 817. -/
theorem blindAuction_block_817_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : x2 ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 817 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 830 (blindAuction_block_817_taken_stack (x2 := x2) (R := R)) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 817) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (830 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 830) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_817_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : x2 ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 817 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 830 (blindAuction_block_817_taken_stack (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_817_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_817_fallthrough`. -/
abbrev blindAuction_block_817_fallthrough_stack {x2 : U256} {R : List U256} : List U256 :=
  (x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 817. -/
theorem blindAuction_block_817_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : x2 = 0)
    (h : RD fork blindAuctionBytecode msg g e0 817 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 827 (blindAuction_block_817_fallthrough_stack (x2 := x2) (R := R)) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 817) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (830 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_817_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : x2 = 0)
    (h : RD fork blindAuctionBytecode msg g e0 817 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 827 (blindAuction_block_817_fallthrough_stack (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_817_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 827. -/
theorem blindAuction_block_827 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 827 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 817) rfl).drop 8 827 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `blindAuction_block_830`. -/
abbrev blindAuction_block_830_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 830. -/
theorem blindAuction_block_830 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations blindAuctionBytecode) x2.toNat = true)
    (h : RD fork blindAuctionBytecode msg g e0 830 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 x2.toNat (blindAuction_block_830_stack (R := R)) mem rdata st (C + (13)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 830) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.jump d3.head hvalid
  exact RD.normalizeCounters r4 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_830_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations blindAuctionBytecode) x2.toNat = true)
    (h : RD fork blindAuctionBytecode msg g e0 830 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 x2.toNat (blindAuction_block_830_stack (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_830 hF hvalid h)

/-- Final stack for bytecode block summary `blindAuction_block_834_taken`. -/
abbrev blindAuction_block_834_taken_stack {msg : Message fork} {st : TransactionState} {R : List U256} {kb848 : ByteArray} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb848))) :: R)

/-- Final memory for bytecode block summary `blindAuction_block_834_taken`. -/
abbrev blindAuction_block_834_taken_memory {msg : Message fork} {mem : ByteArray} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (7 : U256))

/-- Automatically generated RD summary for bytecode block at pc 834. -/
theorem blindAuction_block_834_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {kb848 : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hk848 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (7 : U256)) 0 kb848)
    (hks848 : kb848.size = 64)
    (hcond : (isZero (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb848)))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 834 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 884 (blindAuction_block_834_taken_stack (msg := msg) (st := st) (R := R) (kb848 := kb848)) (blindAuction_block_834_taken_memory (msg := msg) (mem := mem)) rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 834) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.caller d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.mstoreW d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (7 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (32 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.mstoreW d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (64 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.swap1 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.keccakHolds d11.head hk848 hks848 rfl
  have d12 := d11.next 1 rfl
  obtain ⟨C1, hC1, r13⟩ := r12.sload d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup1 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.iszero d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (884 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jumpiT d16.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 884) rfl rfl)
  exact ⟨_, by omega, r17⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_834_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {kb848 : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hk848 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (7 : U256)) 0 kb848)
    (hks848 : kb848.size = 64)
    (hcond : (isZero (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb848)))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 834 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 884 (blindAuction_block_834_taken_stack (msg := msg) (st := st) (R := R) (kb848 := kb848)) (blindAuction_block_834_taken_memory (msg := msg) (mem := mem)) rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_834_taken hF hstack hk848 hks848 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_834_fallthrough`. -/
abbrev blindAuction_block_834_fallthrough_stack {msg : Message fork} {st : TransactionState} {R : List U256} {kb848 : ByteArray} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb848))) :: R)

/-- Final memory for bytecode block summary `blindAuction_block_834_fallthrough`. -/
abbrev blindAuction_block_834_fallthrough_memory {msg : Message fork} {mem : ByteArray} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (7 : U256))

/-- Automatically generated RD summary for bytecode block at pc 834. -/
theorem blindAuction_block_834_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {kb848 : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hk848 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (7 : U256)) 0 kb848)
    (hks848 : kb848.size = 64)
    (hcond : (isZero (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb848)))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 834 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 856 (blindAuction_block_834_fallthrough_stack (msg := msg) (st := st) (R := R) (kb848 := kb848)) (blindAuction_block_834_fallthrough_memory (msg := msg) (mem := mem)) rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 834) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.caller d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.mstoreW d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (7 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (32 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.mstoreW d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (64 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.swap1 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.keccakHolds d11.head hk848 hks848 rfl
  have d12 := d11.next 1 rfl
  obtain ⟨C1, hC1, r13⟩ := r12.sload d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup1 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.iszero d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (884 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jumpiNT d16.head hcond
  exact ⟨_, by omega, r17⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_834_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {kb848 : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hk848 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (7 : U256)) 0 kb848)
    (hks848 : kb848.size = 64)
    (hcond : (isZero (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb848)))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 834 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 856 (blindAuction_block_834_fallthrough_stack (msg := msg) (st := st) (R := R) (kb848 := kb848)) (blindAuction_block_834_fallthrough_memory (msg := msg) (mem := mem)) rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_834_fallthrough hF hstack hk848 hks848 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_856`. -/
abbrev blindAuction_block_856_stack {msg : Message fork} {x0 : U256} {R : List U256} {m874 : U256} : List U256 :=
  (m874 :: x0 :: msg.caller.toU256 :: (0 : U256) :: x0 :: R)

/-- Final memory for bytecode block summary `blindAuction_block_856`. -/
abbrev blindAuction_block_856_memory {msg : Message fork} {mem : ByteArray} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (7 : U256))

/-- Automatically generated RD summary for bytecode block at pc 856. -/
theorem blindAuction_block_856 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {kb870 : ByteArray} {m874 : U256}
    (hstack : R.length + 6 ≤ 1024)
    (hk870 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (7 : U256)) 0 kb870)
    (hks870 : kb870.size = 64)
    (hstatic : msg.isStatic = false)
    (hm874 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (7 : U256)) 64 (wordBytes m874))
    (h : RD fork blindAuctionBytecode msg g e0 856 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 754 (blindAuction_block_856_stack (msg := msg) (x0 := x0) (R := R) (m874 := m874)) (blindAuction_block_856_memory (msg := msg) (mem := mem)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb870)) (0 : U256)) C' := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 834) rfl).drop 17 856 rfl
  have r1 := r0.caller d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.mstoreW d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (7 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.push1 (32 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.mstoreW d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (64 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup1 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup3 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.keccakHolds d11.head hk870 hks870 rfl
  have d12 := d11.next 1 rfl
  have r13 := r12.dup3 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head
  have d14 := d13.next 1 rfl
  obtain ⟨C1, hC1, r15⟩ := r14.sstore d14.head hstatic
  have d15 := d14.next 1 rfl
  have r16 := r15.mloadHolds d15.head hm874
  have d16 := d15.next 1 rfl
  have r17 := r16.swap1 d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.swap2 d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.swap1 d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.dup4 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.swap1 d20.head
  have d21 := d20.next 1 rfl
  have r22 := r21.push2 (754 : U256) d21.head d21.data (by rd_ov)
  have d22 := d21.next 3 rfl
  have r23 := r22.jump d22.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 754) rfl rfl)
  exact ⟨_, by omega, r23⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_856_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {kb870 : ByteArray} {m874 : U256}
    (hstack : R.length + 6 ≤ 1024)
    (hk870 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (7 : U256)) 0 kb870)
    (hks870 : kb870.size = 64)
    (hstatic : msg.isStatic = false)
    (hm874 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (7 : U256)) 64 (wordBytes m874))
    (h : RD fork blindAuctionBytecode msg g e0 856 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 754 (blindAuction_block_856_stack (msg := msg) (x0 := x0) (R := R) (m874 := m874)) (blindAuction_block_856_memory (msg := msg) (mem := mem)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb870)) (0 : U256)) C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_856 hF hstack hk870 hks870 hstatic hm874 h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_884`. -/
abbrev blindAuction_block_884_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 884. -/
theorem blindAuction_block_884 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations blindAuctionBytecode) x1.toNat = true)
    (h : RD fork blindAuctionBytecode msg g e0 884 (x0 :: x1 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 x1.toNat (blindAuction_block_884_stack (R := R)) mem rdata st (C + (11)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 884) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.jump d2.head hvalid
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_884_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations blindAuctionBytecode) x1.toNat = true)
    (h : RD fork blindAuctionBytecode msg g e0 884 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 x1.toNat (blindAuction_block_884_stack (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_884 hF hvalid h)

/-- Final stack for bytecode block summary `blindAuction_block_887_taken`. -/
abbrev blindAuction_block_887_taken_stack {msg : Message fork} {st : TransactionState} {R : List U256} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (1 : U256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 887. -/
theorem blindAuction_block_887_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (greaterThan msg.blockEnv.timestamp (st.getStorage msg.currentTarget (U256.toBeBytes (1 : U256)))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 887 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 925 (blindAuction_block_887_taken_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 887) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.timestamp d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.gt d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (925 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 925) rfl rfl)
  exact ⟨_, by omega, r8⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_887_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (greaterThan msg.blockEnv.timestamp (st.getStorage msg.currentTarget (U256.toBeBytes (1 : U256)))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 887 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 925 (blindAuction_block_887_taken_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_887_taken hF hstack hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_887_fallthrough`. -/
abbrev blindAuction_block_887_fallthrough_stack {msg : Message fork} {st : TransactionState} {R : List U256} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (1 : U256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 887. -/
theorem blindAuction_block_887_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (greaterThan msg.blockEnv.timestamp (st.getStorage msg.currentTarget (U256.toBeBytes (1 : U256)))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 887 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 898 (blindAuction_block_887_fallthrough_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 887) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.timestamp d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.gt d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (925 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond
  exact ⟨_, by omega, r8⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_887_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (greaterThan msg.blockEnv.timestamp (st.getStorage msg.currentTarget (U256.toBeBytes (1 : U256)))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 887 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 898 (blindAuction_block_887_fallthrough_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_887_fallthrough hF hstack hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_898`. -/
abbrev blindAuction_block_898_stack {x0 : U256} {R : List U256} {m900 : U256} : List U256 :=
  (((36 : U256) + m900) :: x0 :: R)

/-- Final memory for bytecode block summary `blindAuction_block_898`. -/
abbrev blindAuction_block_898_memory {mem : ByteArray} {x0 : U256} {m900 : U256} : ByteArray :=
  (writeWord (writeWord mem m900 (bitwiseShl (226 : U256) (177039561 : U256))) (m900 + (4 : U256)) x0)

/-- Automatically generated RD summary for bytecode block at pc 898. -/
theorem blindAuction_block_898 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m900 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm900 : Holds mem 64 (wordBytes m900))
    (h : RD fork blindAuctionBytecode msg g e0 898 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 600 (blindAuction_block_898_stack (x0 := x0) (R := R) (m900 := m900)) (blindAuction_block_898_memory (mem := mem) (x0 := x0) (m900 := m900)) rdata st (C + (56 + growCost mem [(m900, 32)] + growCost (writeWord mem m900 (bitwiseShl (226 : U256) (177039561 : U256))) [((m900 + (4 : U256)), 32)])) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 887) rfl).drop 8 898 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mloadHolds d1.head hm900
  have d2 := d1.next 1 rfl
  have r3 := r2.push4 (177039561 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 5 rfl
  have r4 := r3.push1 (226 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (4 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup2 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup3 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap1 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.mstoreW d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (36 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.add d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (600 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jump d16.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 600) rfl rfl)
  exact RD.normalizeCounters r17 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_898_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m900 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm900 : Holds mem 64 (wordBytes m900))
    (h : RD fork blindAuctionBytecode msg g e0 898 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 600 (blindAuction_block_898_stack (x0 := x0) (R := R) (m900 := m900)) (blindAuction_block_898_memory (mem := mem) (x0 := x0) (m900 := m900)) rdata st C' := by
  exact RD.pack (blindAuction_block_898 hF hstack hm900 h)

/-- Final stack for bytecode block summary `blindAuction_block_925_taken`. -/
abbrev blindAuction_block_925_taken_stack {msg : Message fork} {st : TransactionState} {R : List U256} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 925. -/
theorem blindAuction_block_925_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (lessThan msg.blockEnv.timestamp (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 925 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 963 (blindAuction_block_925_taken_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 925) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (2 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.timestamp d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.lt d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (963 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 963) rfl rfl)
  exact ⟨_, by omega, r8⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_925_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (lessThan msg.blockEnv.timestamp (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 925 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 963 (blindAuction_block_925_taken_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_925_taken hF hstack hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_925_fallthrough`. -/
abbrev blindAuction_block_925_fallthrough_stack {msg : Message fork} {st : TransactionState} {R : List U256} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 925. -/
theorem blindAuction_block_925_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (lessThan msg.blockEnv.timestamp (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 925 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 936 (blindAuction_block_925_fallthrough_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 925) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (2 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.timestamp d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.lt d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (963 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond
  exact ⟨_, by omega, r8⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_925_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (lessThan msg.blockEnv.timestamp (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 925 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 936 (blindAuction_block_925_fallthrough_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_925_fallthrough hF hstack hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_936`. -/
abbrev blindAuction_block_936_stack {x0 : U256} {R : List U256} {m938 : U256} : List U256 :=
  (((36 : U256) + m938) :: x0 :: R)

/-- Final memory for bytecode block summary `blindAuction_block_936`. -/
abbrev blindAuction_block_936_memory {mem : ByteArray} {x0 : U256} {m938 : U256} : ByteArray :=
  (writeWord (writeWord mem m938 (bitwiseShl (225 : U256) (881797953 : U256))) (m938 + (4 : U256)) x0)

/-- Automatically generated RD summary for bytecode block at pc 936. -/
theorem blindAuction_block_936 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m938 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm938 : Holds mem 64 (wordBytes m938))
    (h : RD fork blindAuctionBytecode msg g e0 936 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 600 (blindAuction_block_936_stack (x0 := x0) (R := R) (m938 := m938)) (blindAuction_block_936_memory (mem := mem) (x0 := x0) (m938 := m938)) rdata st (C + (56 + growCost mem [(m938, 32)] + growCost (writeWord mem m938 (bitwiseShl (225 : U256) (881797953 : U256))) [((m938 + (4 : U256)), 32)])) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 925) rfl).drop 8 936 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mloadHolds d1.head hm938
  have d2 := d1.next 1 rfl
  have r3 := r2.push4 (881797953 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 5 rfl
  have r4 := r3.push1 (225 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (4 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup2 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup3 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap1 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.mstoreW d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (36 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.add d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (600 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jump d16.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 600) rfl rfl)
  exact RD.normalizeCounters r17 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_936_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m938 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm938 : Holds mem 64 (wordBytes m938))
    (h : RD fork blindAuctionBytecode msg g e0 936 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 600 (blindAuction_block_936_stack (x0 := x0) (R := R) (m938 := m938)) (blindAuction_block_936_memory (mem := mem) (x0 := x0) (m938 := m938)) rdata st C' := by
  exact RD.pack (blindAuction_block_936 hF hstack hm938 h)

/-- Final stack for bytecode block summary `blindAuction_block_963_taken`. -/
abbrev blindAuction_block_963_taken_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {x5 : U256} {x6 : U256} {R : List U256} {kb977 : ByteArray} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb977))) :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R)

/-- Final memory for bytecode block summary `blindAuction_block_963_taken`. -/
abbrev blindAuction_block_963_taken_memory {msg : Message fork} {mem : ByteArray} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256))

/-- Automatically generated RD summary for bytecode block at pc 963. -/
theorem blindAuction_block_963_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256} {kb977 : ByteArray}
    (hstack : R.length + 10 ≤ 1024)
    (hk977 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) 0 kb977)
    (hks977 : kb977.size = 64)
    (hcond : (equal (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb977))) x6) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 963 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 989 (blindAuction_block_963_taken_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R) (kb977 := kb977)) (blindAuction_block_963_taken_memory (msg := msg) (mem := mem)) rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 963) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.caller d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.mstoreW d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (4 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (32 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.mstoreW d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (64 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.swap1 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.keccakHolds d11.head hk977 hks977 rfl
  have d12 := d11.next 1 rfl
  obtain ⟨C1, hC1, r13⟩ := r12.sload d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup8 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup2 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.eq d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.push2 (989 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 3 rfl
  have r18 := r17.jumpiT d17.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 989) rfl rfl)
  exact ⟨_, by omega, r18⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_963_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256} {kb977 : ByteArray}
    (hstack : R.length + 10 ≤ 1024)
    (hk977 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) 0 kb977)
    (hks977 : kb977.size = 64)
    (hcond : (equal (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb977))) x6) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 963 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 989 (blindAuction_block_963_taken_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R) (kb977 := kb977)) (blindAuction_block_963_taken_memory (msg := msg) (mem := mem)) rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_963_taken hF hstack hk977 hks977 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_963_fallthrough`. -/
abbrev blindAuction_block_963_fallthrough_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {x5 : U256} {x6 : U256} {R : List U256} {kb977 : ByteArray} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb977))) :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R)

/-- Final memory for bytecode block summary `blindAuction_block_963_fallthrough`. -/
abbrev blindAuction_block_963_fallthrough_memory {msg : Message fork} {mem : ByteArray} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256))

/-- Automatically generated RD summary for bytecode block at pc 963. -/
theorem blindAuction_block_963_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256} {kb977 : ByteArray}
    (hstack : R.length + 10 ≤ 1024)
    (hk977 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) 0 kb977)
    (hks977 : kb977.size = 64)
    (hcond : (equal (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb977))) x6) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 963 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 986 (blindAuction_block_963_fallthrough_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R) (kb977 := kb977)) (blindAuction_block_963_fallthrough_memory (msg := msg) (mem := mem)) rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 963) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.caller d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.mstoreW d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (4 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (32 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.mstoreW d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (64 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.swap1 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.keccakHolds d11.head hk977 hks977 rfl
  have d12 := d11.next 1 rfl
  obtain ⟨C1, hC1, r13⟩ := r12.sload d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup8 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup2 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.eq d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.push2 (989 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 3 rfl
  have r18 := r17.jumpiNT d17.head hcond
  exact ⟨_, by omega, r18⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_963_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256} {kb977 : ByteArray}
    (hstack : R.length + 10 ≤ 1024)
    (hk977 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) 0 kb977)
    (hks977 : kb977.size = 64)
    (hcond : (equal (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb977))) x6) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 963 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 986 (blindAuction_block_963_fallthrough_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R) (kb977 := kb977)) (blindAuction_block_963_fallthrough_memory (msg := msg) (mem := mem)) rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_963_fallthrough hF hstack hk977 hks977 hcond h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 986. -/
theorem blindAuction_block_986 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 986 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 963) rfl).drop 18 986 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Automatically generated RD summary for bytecode block at pc 989. -/
theorem blindAuction_block_989_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (equal x0 x5) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 989 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1000 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 989) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup6 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.eq d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (1000 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1000) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_989_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (equal x0 x5) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 989 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1000 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C' := by
  exact RD.pack (blindAuction_block_989_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 989. -/
theorem blindAuction_block_989_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (equal x0 x5) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 989 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 997 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 989) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup6 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.eq d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (1000 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_989_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (equal x0 x5) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 989 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 997 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C' := by
  exact RD.pack (blindAuction_block_989_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 997. -/
theorem blindAuction_block_997 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 997 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 989) rfl).drop 6 997 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Automatically generated RD summary for bytecode block at pc 1000. -/
theorem blindAuction_block_1000_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (equal x0 x3) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1000 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1011 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1000) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup4 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.eq d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (1011 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1011) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1000_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (equal x0 x3) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1000 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1011 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1000_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 1000. -/
theorem blindAuction_block_1000_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (equal x0 x3) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1000 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1008 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1000) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup4 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.eq d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (1011 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1000_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (equal x0 x3) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1000 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1008 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1000_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 1008. -/
theorem blindAuction_block_1008 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1008 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1000) rfl).drop 6 1008 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `blindAuction_block_1011`. -/
abbrev blindAuction_block_1011_stack {R : List U256} : List U256 :=
  ((0 : U256) :: (0 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1011. -/
theorem blindAuction_block_1011 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1011 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1014 (blindAuction_block_1011_stack (R := R)) mem rdata st (C + (6)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1011) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1011_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1011 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1014 (blindAuction_block_1011_stack (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1011 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 1014. -/
theorem blindAuction_block_1014_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (lessThan x0 x2)) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1014 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1331 (x0 :: x1 :: x2 :: R) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1014) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.lt d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (1331 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1331) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1014_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (lessThan x0 x2)) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1014 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1331 (x0 :: x1 :: x2 :: R) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1014_taken hF hstack hcond h)

end BlindAuction.RuntimeBlocks
