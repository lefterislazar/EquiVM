import Examples.OpenZeppelinBench.ERC6909.TransferFrom.Decode
import Examples.OpenZeppelinBench.ERC6909.Routines

/-!
# `transferFrom` EVM traces over the block summaries

The external wrapper (block 388) decodes `(sender, receiver, id, amount)` (decoder 1954 in
`Routines.lean`) and enters the body at 556 (block 402). The body checks `msg.sender`:

* `sender == msg.sender` (block 556 taken, 620 taken) skips the allowance;
* otherwise block 578 loads `_operatorApprovals[sender][msg.sender]`; an operator skips the
  allowance (620 taken), anyone else calls `_spendAllowance(sender, msg.sender, id, amount)` at
  1147 (blocks 620, 626), which leaves an infinite allowance alone (1147 taken, 1316), reverts
  with `ERC6909InsufficientAllowance` (1202, 1210, 698) or stores the debited allowance
  (1202 taken, 1266, 1316);

and all paths meet at 637, which calls `_transfer(sender, receiver, id, amount)` at 661 with
return address 649 (`Routines.lean`); block 649 then returns `true` (blocks 193, 165).

The paths to 637 end in `erc6909TransferFrom637` cursors over any accounts `σ'` and any
`erc6909Mem` memory; the `erc6909TransferFrom637_*` lemmas finish them, phrased in the
source-level words of `Decode.lean` read in `initState σ' g A I`.
-/

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace OpenZeppelinBench.ERC6909

/-! ## `_spendAllowance` (pc 1147) -/

/-- The slot of `_allowances[owner][spender][id]`. -/
abbrev erc6909AllowanceSlot (owner spender id : UInt256) : UInt256 :=
  mapSlot id (mapSlot spender (mapSlot owner ⟨2⟩))

theorem erc6909Lnot0_toNat : (UInt256.lnot ⟨0⟩).toNat = UInt256.size - 1 := by decide

open erc6909BenchBlocks in
/-- `_spendAllowance(owner, spender, id, amount)` leaves an infinite allowance alone and returns
    (blocks 1147, 1316). -/
theorem erc6909Spend1147Max {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {amount id spender owner ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1147)
      (amount :: id :: spender :: owner :: ret :: R) mem aw rdata σ k C)
    (hm : erc6909Mem mem) (hco : owner.toNat < EVM.addressModulus)
    (hcs : spender.toNat < EVM.addressModulus)
    (hmax : UInt256.size - 1 ≤
      (erc6909Store σ ee.codeOwner (erc6909AllowanceSlot owner spender id)).toNat)
    (hret : (D_J erc6909BenchBytecode 0).contains ret = true)
    (hov : R.length + 11 ≤ 1024) :
    ∃ mem' aw' k' C', erc6909Mem mem' ∧
      RD fork erc6909BenchBytecode ee g s0 ret R mem' aw' rdata σ k' C' := by
  obtain ⟨_, _, r1316⟩ := erc6909Bench_block_1147_taken (by rd_stack)
    (by
      rw [erc6909AddrMask_left hco, erc6909AddrMask_right hcs, erc6909Keccak2, erc6909Keccak2,
        erc6909Keccak2]
      exact (show UInt256.isZero (UInt256.lt
          (erc6909Store σ ee.codeOwner (erc6909AllowanceSlot owner spender id))
          (UInt256.lnot ⟨0⟩)) ≠ ⟨0⟩ by
        rw [ult_zero (by rw [erc6909Lnot0_toNat]; exact hmax)]
        decide)) h
  refine ⟨_, _, _, _, ?_, erc6909Bench_block_1316 (by rd_stack) hret r1316⟩
  simp only [rd_block]
  exact erc6909Mem_two (erc6909Mem_two (erc6909Mem_two hm _ _) _ _) _ _

open erc6909BenchBlocks in
/-- `_spendAllowance` loads a finite allowance (blocks 1147, falling through to 1202). -/
theorem erc6909Spend1147NotMax {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {amount id spender owner ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1147)
      (amount :: id :: spender :: owner :: ret :: R) mem aw rdata σ k C)
    (hm : erc6909Mem mem) (hco : owner.toNat < EVM.addressModulus)
    (hcs : spender.toNat < EVM.addressModulus)
    (hnotmax : (erc6909Store σ ee.codeOwner (erc6909AllowanceSlot owner spender id)).toNat <
      UInt256.size - 1)
    (hov : R.length + 11 ≤ 1024) :
    ∃ mem' aw' k' C', erc6909Mem mem' ∧ RD fork erc6909BenchBytecode ee g s0
      (UInt256.ofNat 1202)
      (erc6909Store σ ee.codeOwner (erc6909AllowanceSlot owner spender id) ::
        amount :: id :: spender :: owner :: ret :: R) mem' aw' rdata σ k' C' := by
  obtain ⟨_, _, r1202⟩ := erc6909Bench_block_1147_fallthrough (by rd_stack)
    (by
      rw [erc6909AddrMask_left hco, erc6909AddrMask_right hcs, erc6909Keccak2, erc6909Keccak2,
        erc6909Keccak2]
      exact (show UInt256.isZero (UInt256.lt
          (erc6909Store σ ee.codeOwner (erc6909AllowanceSlot owner spender id))
          (UInt256.lnot ⟨0⟩)) = ⟨0⟩ by
        rw [ult_one (by rw [erc6909Lnot0_toNat]; exact hnotmax)]
        decide)) h
  refine ⟨_, _, _, _, ?_, r1202.e69Cast ?_ rfl rfl⟩
  · simp only [rd_block]
    exact erc6909Mem_two (erc6909Mem_two (erc6909Mem_two hm _ _) _ _) _ _
  · simp only [rd_block]
    rw [erc6909AddrMask_left hco, erc6909AddrMask_right hcs, erc6909Keccak2, erc6909Keccak2,
      erc6909Keccak2]
    rfl

open erc6909BenchBlocks in
/-- `_spendAllowance` reverts with `ERC6909InsufficientAllowance` (blocks 1147, 1202, 1210,
    698). -/
theorem erc6909Spend1147Insufficient {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {amount id spender owner ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1147)
      (amount :: id :: spender :: owner :: ret :: R) mem aw rdata σ k C)
    (hm : erc6909Mem mem) (hco : owner.toNat < EVM.addressModulus)
    (hcs : spender.toNat < EVM.addressModulus)
    (hnotmax : (erc6909Store σ ee.codeOwner (erc6909AllowanceSlot owner spender id)).toNat <
      UInt256.size - 1)
    (hlt : (erc6909Store σ ee.codeOwner (erc6909AllowanceSlot owner spender id)).toNat <
      amount.toNat)
    (hov : R.length + 11 ≤ 1024) :
    RDrev fork erc6909BenchBytecode g s0 := by
  obtain ⟨_, _, _, _, _, r1202⟩ := erc6909Spend1147NotMax h hm hco hcs hnotmax hov
  exact erc6909Bench_block_698 (by rd_stack) (erc6909Bench_block_1210 (by rd_stack)
    (erc6909Bench_block_1202_fallthrough (by rd_stack) (by rw [ult_one hlt]; decide) r1202))

open erc6909BenchBlocks in
/-- `_spendAllowance` stores the debited allowance and returns (blocks 1147, 1202, 1266,
    1316). -/
theorem erc6909Spend1147Debit {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {amount id spender owner ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1147)
      (amount :: id :: spender :: owner :: ret :: R) mem aw rdata σ k C)
    (hm : erc6909Mem mem) (hco : owner.toNat < EVM.addressModulus)
    (hcs : spender.toNat < EVM.addressModulus)
    (hnotmax : (erc6909Store σ ee.codeOwner (erc6909AllowanceSlot owner spender id)).toNat <
      UInt256.size - 1)
    (henough : amount.toNat ≤
      (erc6909Store σ ee.codeOwner (erc6909AllowanceSlot owner spender id)).toNat)
    (hperm : ee.perm = true) (hret : (D_J erc6909BenchBytecode 0).contains ret = true)
    (hov : R.length + 12 ≤ 1024) :
    ∃ mem' aw' k' C', erc6909Mem mem' ∧ RD fork erc6909BenchBytecode ee g s0 ret R mem' aw'
      rdata (sstoreAccountMap ee.codeOwner σ (erc6909AllowanceSlot owner spender id)
        (UInt256.sub (erc6909Store σ ee.codeOwner (erc6909AllowanceSlot owner spender id))
          amount)) k' C' := by
  obtain ⟨_, _, _, _, hm1, r1202⟩ := erc6909Spend1147NotMax h hm hco hcs hnotmax (by omega)
  obtain ⟨_, _, r1316⟩ := erc6909Bench_block_1266 (by rd_stack) hperm
    (erc6909Bench_block_1202_taken (by rd_stack) (by rw [ult_zero henough]; decide) r1202)
  refine ⟨_, _, _, _, ?_, (erc6909Bench_block_1316 (by rd_stack) hret r1316).e69Cast rfl rfl ?_⟩
  · simp only [rd_block]
    exact erc6909Mem_two (erc6909Mem_two (erc6909Mem_two hm1 _ _) _ _) _ _
  · rw [erc6909AddrMask_right hco, erc6909AddrMask_right hcs, erc6909Keccak2, erc6909Keccak2,
      erc6909Keccak2]
    rfl

/-- The allowance debit halts at its `SSTORE` in static mode: the steps of the generated
    summary `erc6909Bench_block_1266` up to `RD.sstoreStatic`. -/
theorem erc6909Static1266 {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024) (hperm : ee.perm = false)
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1266)
      (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C) :
    RDstatic fork erc6909BenchBytecode g s0 := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.ERC6909.Bytecode.decodes_code (t := 1266) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 1) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (UInt256.ofNat 1) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (UInt256.ofNat 160) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup1 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.and d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push0 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup2 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := RD.genMstore r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 2) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.push1 (UInt256.ofNat 32) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.swap1 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup2 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := RD.genMstore r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (UInt256.ofNat 64) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.dup1 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup4 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := RD.genKeccak256 r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.swap4 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.dup9 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.and d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.dup4 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := RD.genMstore r26 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.swap3 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.dup2 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := RD.genMstore r29 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.dup3 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.dup3 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := RD.genKeccak256 r32 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.dup7 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.dup4 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := RD.genMstore r35 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.swap1 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := RD.genMstore r37 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := RD.genKeccak256 r38 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.dup3 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.dup3 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.sub d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.swap1 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  exact RD.sstoreStatic r43 hperm d43.head (by evm_ov)

open erc6909BenchBlocks in
/-- `_spendAllowance` halts at the allowance debit's `SSTORE` in static mode (blocks 1147, 1202,
    1266). -/
theorem erc6909Spend1147Static {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {amount id spender owner ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1147)
      (amount :: id :: spender :: owner :: ret :: R) mem aw rdata σ k C)
    (hm : erc6909Mem mem) (hco : owner.toNat < EVM.addressModulus)
    (hcs : spender.toNat < EVM.addressModulus)
    (hnotmax : (erc6909Store σ ee.codeOwner (erc6909AllowanceSlot owner spender id)).toNat <
      UInt256.size - 1)
    (henough : amount.toNat ≤
      (erc6909Store σ ee.codeOwner (erc6909AllowanceSlot owner spender id)).toNat)
    (hperm : ee.perm = false) (hov : R.length + 12 ≤ 1024) :
    RDstatic fork erc6909BenchBytecode g s0 := by
  obtain ⟨_, _, _, _, _, r1202⟩ := erc6909Spend1147NotMax h hm hco hcs hnotmax (by omega)
  exact erc6909Static1266 (by rd_stack) hperm
    (erc6909Bench_block_1202_taken (by rd_stack) (by rw [ult_zero henough]; decide) r1202)

/-! ## Source-level words in the routines' vocabulary -/

theorem transferFromSenderBalanceSlot_eq {I : ExecutionEnv}
    (hcs : (transferFromSenderWord I).toNat < EVM.addressModulus) :
    transferFromSenderBalanceSlot I =
      erc6909BalanceSlot (transferFromSenderWord I) (transferFromIdWord I) := by
  rw [transferFromSenderBalanceSlot, balanceSlot, keyValueToWord_address_of_canonical _ hcs,
    keyValueToWord_uint256]

theorem transferFromReceiverBalanceSlot_eq {I : ExecutionEnv}
    (hcr : (transferFromReceiverWord I).toNat < EVM.addressModulus) :
    transferFromReceiverBalanceSlot I =
      erc6909BalanceSlot (transferFromReceiverWord I) (transferFromIdWord I) := by
  rw [transferFromReceiverBalanceSlot, balanceSlot, keyValueToWord_address_of_canonical _ hcr,
    keyValueToWord_uint256]

theorem transferFromCallerKey (I : ExecutionEnv) :
    keyValueToWord (.address I.source) = transferFromCallerWord I := by
  rw [← transferFromCaller_ofNat I]
  exact keyValueToWord_address_of_canonical _ (transferFromCallerWord_canonical I)

theorem transferFromOperatorSlotI_eq {I : ExecutionEnv}
    (hcs : (transferFromSenderWord I).toNat < EVM.addressModulus) :
    transferFromOperatorSlotI I =
      mapSlot (transferFromCallerWord I) (mapSlot (transferFromSenderWord I) ⟨1⟩) := by
  rw [transferFromOperatorSlotI, operatorApprovalSlot, transferFromCallerKey,
    keyValueToWord_address_of_canonical _ hcs]

theorem transferFromAllowanceSlotI_eq {I : ExecutionEnv}
    (hcs : (transferFromSenderWord I).toNat < EVM.addressModulus) :
    transferFromAllowanceSlotI I = erc6909AllowanceSlot (transferFromSenderWord I)
      (transferFromCallerWord I) (transferFromIdWord I) := by
  rw [transferFromAllowanceSlotI, allowanceSlot, transferFromCallerKey,
    keyValueToWord_address_of_canonical _ hcs, keyValueToWord_uint256]

theorem transferFromStorageLoad_init (σ : AccountMap) (g : Sat256) (A : Substate)
    (I : ExecutionEnv) (slot : UInt256) :
    Stele.EVM.storageLoad (initState σ g A I) (initState σ g A I).executionEnv.codeOwner slot =
      erc6909Store σ I.codeOwner slot := by
  simp [initState, Stele.EVM.storageLoad, State.lookupAccount, Account.lookupStorage,
    erc6909Store]

theorem transferFromOperatorWord_eq (σ : AccountMap) (g : Sat256) (A : Substate)
    {I : ExecutionEnv} (hcs : (transferFromSenderWord I).toNat < EVM.addressModulus) :
    transferFromOperatorWord (initState σ g A I) I = UInt256.land (UInt256.ofNat 255)
      (erc6909Store σ I.codeOwner
        (mapSlot (transferFromCallerWord I) (mapSlot (transferFromSenderWord I) ⟨1⟩))) := by
  rw [transferFromOperatorWord, transferFromOperatorSlot_init, transferFromStorageLoad_init,
    transferFromOperatorSlotI_eq hcs, u256_land_comm]
  rfl

theorem transferFromCurrentAllowanceWord_eq (σ : AccountMap) (g : Sat256) (A : Substate)
    {I : ExecutionEnv} (hcs : (transferFromSenderWord I).toNat < EVM.addressModulus) :
    transferFromCurrentAllowanceWord (initState σ g A I) I = erc6909Store σ I.codeOwner
      (erc6909AllowanceSlot (transferFromSenderWord I) (transferFromCallerWord I)
        (transferFromIdWord I)) := by
  rw [transferFromCurrentAllowanceWord, transferFromAllowanceSlot_init,
    transferFromStorageLoad_init, transferFromAllowanceSlotI_eq hcs]

/-- The accounts after the allowance debit, in the routines' vocabulary. -/
theorem transferFromAllowanceAcc_eq (σ : AccountMap) (g : Sat256) (A : Substate)
    {I : ExecutionEnv} (hcs : (transferFromSenderWord I).toNat < EVM.addressModulus)
    (henough : (transferFromAmountWord I).toNat ≤
      (transferFromCurrentAllowanceWord (initState σ g A I) I).toNat) :
    sstoreAccountMap I.codeOwner σ
        (erc6909AllowanceSlot (transferFromSenderWord I) (transferFromCallerWord I)
          (transferFromIdWord I))
        (UInt256.sub (erc6909Store σ I.codeOwner
          (erc6909AllowanceSlot (transferFromSenderWord I) (transferFromCallerWord I)
            (transferFromIdWord I))) (transferFromAmountWord I)) =
      sstoreAccountMap I.codeOwner σ (transferFromAllowanceSlotI I)
        (transferFromAllowanceDebitWord (initState σ g A I) I) := by
  have hdebit : UInt256.sub (transferFromCurrentAllowanceWord (initState σ g A I) I)
      (transferFromAmountWord I) = transferFromAllowanceDebitWord (initState σ g A I) I := by
    apply u256_inj
    rw [usub_toNat henough]
    unfold transferFromAllowanceDebitWord
    rw [ulit_toNat' _ (lt_of_le_of_lt
      (Nat.sub_le (transferFromCurrentAllowanceWord (initState σ g A I) I).toNat
        (transferFromAmountWord I).toNat)
      (transferFromCurrentAllowanceWord (initState σ g A I) I).val.isLt)]
  rw [← transferFromCurrentAllowanceWord_eq σ g A hcs, hdebit, transferFromAllowanceSlotI_eq hcs]

theorem transferFromSenderBalanceWord_eq (σ : AccountMap) (g : Sat256) (A : Substate)
    {I : ExecutionEnv} (hcs : (transferFromSenderWord I).toNat < EVM.addressModulus) :
    transferFromSenderBalanceWord (initState σ g A I) I = erc6909Store σ I.codeOwner
      (erc6909BalanceSlot (transferFromSenderWord I) (transferFromIdWord I)) := by
  rw [transferFromSenderBalanceWord, transferFromStorageLoad_init,
    transferFromSenderBalanceSlot_eq hcs]

theorem transferFromTailReceiverBalanceWord_eq (σ : AccountMap) (g : Sat256) (A : Substate)
    (I : ExecutionEnv) :
    transferFromTailReceiverBalanceWord (initState σ g A I) I =
      erc6909Store (sstoreAccountMap I.codeOwner σ (transferFromSenderBalanceSlot I)
        (transferFromTailSenderDebitWord (initState σ g A I) I)) I.codeOwner
        (transferFromReceiverBalanceSlot I) := by
  simp [transferFromTailReceiverBalanceWord, transferFromTailAfterSenderBalanceState,
    initState, Stele.EVM.storageLoad, State.lookupAccount, Account.lookupStorage,
    storageStore_accountMap, erc6909Store]

/-- `_update`'s debited accounts are the source-level ones. -/
theorem transferFromTailDebitAcc_eq {σ : AccountMap} {g : Sat256} {A : Substate}
    {I : ExecutionEnv} (hcs : (transferFromSenderWord I).toNat < EVM.addressModulus)
    (henough : (transferFromAmountWord I).toNat ≤
      (transferFromSenderBalanceWord (initState σ g A I) I).toNat) :
    erc6909DebitAcc I.codeOwner σ (transferFromSenderWord I) (transferFromIdWord I)
        (transferFromAmountWord I) =
      sstoreAccountMap I.codeOwner σ (transferFromSenderBalanceSlot I)
        (transferFromTailSenderDebitWord (initState σ g A I) I) := by
  have hdebit : UInt256.sub (transferFromSenderBalanceWord (initState σ g A I) I)
      (transferFromAmountWord I) = transferFromTailSenderDebitWord (initState σ g A I) I := by
    apply u256_inj
    rw [usub_toNat henough]
    unfold transferFromTailSenderDebitWord
    rw [ulit_toNat' _ (lt_of_le_of_lt
      (Nat.sub_le (transferFromSenderBalanceWord (initState σ g A I) I).toNat
        (transferFromAmountWord I).toNat)
      (transferFromSenderBalanceWord (initState σ g A I) I).val.isLt)]
  rw [erc6909DebitAcc, ← transferFromSenderBalanceWord_eq σ g A hcs,
    ← transferFromSenderBalanceSlot_eq hcs, hdebit]

/-- The receiver's credited balance, in the routines' vocabulary. -/
theorem transferFromTailReceiverCreditNat_eq {σ : AccountMap} {g : Sat256} {A : Substate}
    {I : ExecutionEnv} (hcs : (transferFromSenderWord I).toNat < EVM.addressModulus)
    (hcr : (transferFromReceiverWord I).toNat < EVM.addressModulus)
    (henough : (transferFromAmountWord I).toNat ≤
      (transferFromSenderBalanceWord (initState σ g A I) I).toNat) :
    transferFromTailReceiverCreditNat (initState σ g A I) I =
      (erc6909Store (erc6909DebitAcc I.codeOwner σ (transferFromSenderWord I)
          (transferFromIdWord I) (transferFromAmountWord I)) I.codeOwner
        (erc6909BalanceSlot (transferFromReceiverWord I) (transferFromIdWord I))).toNat +
        (transferFromAmountWord I).toNat := by
  rw [transferFromTailReceiverCreditNat, transferFromTailDebitAcc_eq hcs henough,
    ← transferFromReceiverBalanceSlot_eq hcr, ← transferFromTailReceiverBalanceWord_eq]

/-- `_update`'s debited and credited accounts are the source-level ones. -/
theorem transferFromTailAcc_eq {σ : AccountMap} {g : Sat256} {A : Substate}
    {I : ExecutionEnv} (hcs : (transferFromSenderWord I).toNat < EVM.addressModulus)
    (hcr : (transferFromReceiverWord I).toNat < EVM.addressModulus)
    (henough : (transferFromAmountWord I).toNat ≤
      (transferFromSenderBalanceWord (initState σ g A I) I).toNat)
    (hfit : transferFromTailReceiverCreditNat (initState σ g A I) I < UInt256.size) :
    erc6909CreditAcc I.codeOwner
        (erc6909DebitAcc I.codeOwner σ (transferFromSenderWord I) (transferFromIdWord I)
          (transferFromAmountWord I))
        (transferFromReceiverWord I) (transferFromIdWord I) (transferFromAmountWord I) =
      sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner σ (transferFromSenderBalanceSlot I)
          (transferFromTailSenderDebitWord (initState σ g A I) I))
        (transferFromReceiverBalanceSlot I)
        (transferFromTailReceiverCreditWord (initState σ g A I) I) := by
  have hnew : transferFromTailReceiverBalanceWord (initState σ g A I) I +
      transferFromAmountWord I = transferFromTailReceiverCreditWord (initState σ g A I) I := by
    apply u256_inj
    rw [uadd_toNat, Nat.mod_eq_of_lt (by simpa [transferFromTailReceiverCreditNat] using hfit)]
    unfold transferFromTailReceiverCreditWord
    rw [ulit_toNat' _ hfit]
    rfl
  rw [erc6909CreditAcc, transferFromTailDebitAcc_eq hcs henough,
    ← transferFromReceiverBalanceSlot_eq hcr, ← transferFromTailReceiverBalanceWord_eq, hnew]

/-! ## From the dispatch arm to 637 -/

/-- The cursor at 637, about to call `_transfer(sender, receiver, id, amount)`, with accounts
    `σ'`. -/
abbrev erc6909TransferFrom637 (fork : Ethereum.Fork) (σ σ' : AccountMap) (A : Substate)
    (I : ExecutionEnv) (g : Sat256) (sel : UInt256) (mem : ByteArray) (aw : UInt256)
    (k C : ℕ) : Prop :=
  RD fork erc6909BenchBytecode I g (initState σ g A I) (UInt256.ofNat 637)
    [transferFromCallerWord I, ⟨0⟩, transferFromAmountWord I, transferFromIdWord I,
      transferFromReceiverWord I, transferFromSenderWord I, UInt256.ofNat 193, sel]
    mem aw ByteArray.empty σ' k C

/-- The cursor at 556, entering the body with the decoded arguments. -/
abbrev erc6909TransferFrom556 (fork : Ethereum.Fork) (σ : AccountMap) (A : Substate)
    (I : ExecutionEnv) (g : Sat256) (sel : UInt256) (k C : ℕ) : Prop :=
  RD fork erc6909BenchBytecode I g (initState σ g A I) (UInt256.ofNat 556)
    [transferFromAmountWord I, transferFromIdWord I, transferFromReceiverWord I,
      transferFromSenderWord I, UInt256.ofNat 193, sel]
    solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C

section
variable {σ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : Sat256} {sel : UInt256}

open erc6909BenchBlocks in
/-- The dispatch arm and decoder (blocks 388, 1954, 402) enter the body at 556. -/
theorem erc6909TransferFromX_to556
    (hsz132 : 132 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcs : (transferFromSenderWord I).toNat < EVM.addressModulus)
    (hcr : (transferFromReceiverWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) ⟨388⟩
      [sel] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, erc6909TransferFrom556 fork σ A I g sel k C := by
  obtain ⟨_, _, r388⟩ := hreach
  obtain ⟨_, _, r402⟩ := erc6909Decode1954 (erc6909Bench_block_388 (by rd_stack) r388)
    (solcCalldataStaticLenCheckOk (words := 4) (by simpa using hsz132) hszhi hsize)
    hcs hcr (by jump_dest) (by rd_stack)
  exact ⟨_, _, erc6909Bench_block_402 (by rd_stack) r402⟩

open erc6909BenchBlocks in
theorem erc6909TransferFromX_shortarg
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 132)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) ⟨388⟩
      [sel] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r388⟩ := hreach
  exact erc6909Decode1954Len (erc6909Bench_block_388 (by rd_stack) r388)
    (solcCalldataStaticLenCheckShort (words := 4) hsz4 (by simpa using hshort) hsize
      (by norm_num)) (by rd_stack)

open erc6909BenchBlocks in
theorem erc6909TransferFromX_hugearg
    (hsize : I.calldata.size < UInt256.size) (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) ⟨388⟩
      [sel] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r388⟩ := hreach
  exact erc6909Decode1954Len (erc6909Bench_block_388 (by rd_stack) r388)
    (solcCalldataStaticLenCheckHuge (words := 4) hbig hsize (by norm_num)) (by rd_stack)

open erc6909BenchBlocks in
theorem erc6909TransferFromX_noncanon_sender
    (hsz132 : 132 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hnc : UInt256.eq (transferFromSenderWord I)
      (UInt256.land (transferFromSenderWord I) solcAddrMask) = ⟨0⟩)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) ⟨388⟩
      [sel] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r388⟩ := hreach
  exact erc6909Decode1954Noncanon0 (erc6909Bench_block_388 (by rd_stack) r388)
    (solcCalldataStaticLenCheckOk (words := 4) (by simpa using hsz132) hszhi hsize) hnc
    (by rd_stack)

open erc6909BenchBlocks in
theorem erc6909TransferFromX_noncanon_receiver
    (hsz132 : 132 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcs : (transferFromSenderWord I).toNat < EVM.addressModulus)
    (hnc : UInt256.eq (transferFromReceiverWord I)
      (UInt256.land (transferFromReceiverWord I) solcAddrMask) = ⟨0⟩)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) ⟨388⟩
      [sel] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r388⟩ := hreach
  exact erc6909Decode1954Noncanon1 (erc6909Bench_block_388 (by rd_stack) r388)
    (solcCalldataStaticLenCheckOk (words := 4) (by simpa using hsz132) hszhi hsize) hcs hnc
    (by rd_stack)

open erc6909BenchBlocks in
/-- `sender == msg.sender` skips the allowance (blocks 556, 620). -/
theorem erc6909TransferFromX_skipCaller_to637 {k C : ℕ}
    (hcs : (transferFromSenderWord I).toNat < EVM.addressModulus)
    (hsenderCaller : transferFromSenderWord I = transferFromCallerWord I)
    (h : erc6909TransferFrom556 fork σ A I g sel k C) :
    ∃ k' C', erc6909TransferFrom637 fork σ σ A I g sel solcFreePtrMem (UInt256.ofNat 3) k' C' := by
  have heq : UInt256.eq (UInt256.ofNat I.source.val)
      (UInt256.land (transferFromSenderWord I) (UInt256.sub (UInt256.shiftLeft
        (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))) = ⟨1⟩ := by
    rw [erc6909AddrMask_right hcs, hsenderCaller]
    exact uInt256_eq_self _
  have r620 := erc6909Bench_block_556_taken (by rd_stack) (by rw [heq]; decide) h
  exact ⟨_, _, erc6909Bench_block_620_taken (by rd_stack) (by rw [heq]; decide) r620⟩

open erc6909BenchBlocks in
/-- `sender != msg.sender`: block 578 loads `_operatorApprovals[sender][msg.sender]`
    (blocks 556, 578). -/
theorem erc6909TransferFromX_operatorLoad {k C : ℕ}
    (hcs : (transferFromSenderWord I).toNat < EVM.addressModulus)
    (hsenderNe : transferFromSenderWord I ≠ transferFromCallerWord I)
    (h : erc6909TransferFrom556 fork σ A I g sel k C) :
    ∃ mem aw k' C', erc6909Mem mem ∧ RD fork erc6909BenchBytecode I g (initState σ g A I)
      (UInt256.ofNat 620)
      [UInt256.isZero (transferFromOperatorWord (initState σ g A I) I),
        transferFromCallerWord I, ⟨0⟩, transferFromAmountWord I, transferFromIdWord I,
        transferFromReceiverWord I, transferFromSenderWord I, UInt256.ofNat 193, sel]
      mem aw ByteArray.empty σ k' C' := by
  have r578 := erc6909Bench_block_556_fallthrough (by rd_stack)
    (by rw [erc6909AddrMask_right hcs]; exact u256_eq_of_ne (fun he => hsenderNe he.symm)) h
  obtain ⟨_, _, r620⟩ := erc6909Bench_block_578 (by rd_stack) r578
  refine ⟨_, _, _, _, ?_, r620.e69Cast ?_ rfl rfl⟩
  · simp only [rd_block]
    exact erc6909Mem_two (erc6909Mem_two erc6909Mem_free _ _) _ _
  · simp only [rd_block]
    rw [erc6909AddrMask_right hcs, erc6909AddrMask_right (transferFromCallerWord_canonical I),
      erc6909Keccak2, erc6909Keccak2, transferFromOperatorWord_eq σ g A hcs]
    rfl

open erc6909BenchBlocks in
/-- An operator skips the allowance (blocks 556, 578, 620). -/
theorem erc6909TransferFromX_operator_to637 {k C : ℕ}
    (hcs : (transferFromSenderWord I).toNat < EVM.addressModulus)
    (hsenderNe : transferFromSenderWord I ≠ transferFromCallerWord I)
    (hop : transferFromOperatorWord (initState σ g A I) I ≠ ⟨0⟩)
    (h : erc6909TransferFrom556 fork σ A I g sel k C) :
    ∃ mem aw k' C', erc6909Mem mem ∧ erc6909TransferFrom637 fork σ σ A I g sel mem aw k' C' := by
  obtain ⟨_, _, _, _, hm, r620⟩ := erc6909TransferFromX_operatorLoad hcs hsenderNe h
  exact ⟨_, _, _, _, hm, erc6909Bench_block_620_taken (by rd_stack)
    (by rw [isZero_eq_zero_of_ne hop]; decide) r620⟩

open erc6909BenchBlocks in
/-- Anyone else calls `_spendAllowance(sender, msg.sender, id, amount)` (blocks 556, 578, 620,
    626). -/
theorem erc6909TransferFromX_toAllowance {k C : ℕ}
    (hcs : (transferFromSenderWord I).toNat < EVM.addressModulus)
    (hsenderNe : transferFromSenderWord I ≠ transferFromCallerWord I)
    (hopZero : transferFromOperatorWord (initState σ g A I) I = ⟨0⟩)
    (h : erc6909TransferFrom556 fork σ A I g sel k C) :
    ∃ mem aw k' C', erc6909Mem mem ∧ RD fork erc6909BenchBytecode I g (initState σ g A I)
      (UInt256.ofNat 1147)
      [transferFromAmountWord I, transferFromIdWord I, transferFromCallerWord I,
        transferFromSenderWord I, UInt256.ofNat 637, transferFromCallerWord I, ⟨0⟩,
        transferFromAmountWord I, transferFromIdWord I, transferFromReceiverWord I,
        transferFromSenderWord I, UInt256.ofNat 193, sel]
      mem aw ByteArray.empty σ k' C' := by
  obtain ⟨_, _, _, _, hm, r620⟩ := erc6909TransferFromX_operatorLoad hcs hsenderNe h
  exact ⟨_, _, _, _, hm, erc6909Bench_block_626 (by rd_stack)
    (erc6909Bench_block_620_fallthrough (by rd_stack) (by rw [hopZero]; decide) r620)⟩

/-- An infinite allowance is left alone. -/
theorem erc6909TransferFromX_allowanceMax_to637 {k C : ℕ}
    (hcs : (transferFromSenderWord I).toNat < EVM.addressModulus)
    (hsenderNe : transferFromSenderWord I ≠ transferFromCallerWord I)
    (hopZero : transferFromOperatorWord (initState σ g A I) I = ⟨0⟩)
    (hmax : UInt256.size - 1 ≤
      (transferFromCurrentAllowanceWord (initState σ g A I) I).toNat)
    (h : erc6909TransferFrom556 fork σ A I g sel k C) :
    ∃ mem aw k' C', erc6909Mem mem ∧ erc6909TransferFrom637 fork σ σ A I g sel mem aw k' C' := by
  obtain ⟨_, _, _, _, hm, r1147⟩ := erc6909TransferFromX_toAllowance hcs hsenderNe hopZero h
  rw [transferFromCurrentAllowanceWord_eq σ g A hcs] at hmax
  exact erc6909Spend1147Max r1147 hm hcs (transferFromCallerWord_canonical I) hmax
    (by jump_dest) (by rd_stack)

/-- A finite allowance below `amount` reverts with `ERC6909InsufficientAllowance`. -/
theorem erc6909TransferFromX_insufficientAllowance {k C : ℕ}
    (hcs : (transferFromSenderWord I).toNat < EVM.addressModulus)
    (hsenderNe : transferFromSenderWord I ≠ transferFromCallerWord I)
    (hopZero : transferFromOperatorWord (initState σ g A I) I = ⟨0⟩)
    (hnotmax : (transferFromCurrentAllowanceWord (initState σ g A I) I).toNat <
      UInt256.size - 1)
    (hlt : (transferFromCurrentAllowanceWord (initState σ g A I) I).toNat <
      (transferFromAmountWord I).toNat)
    (h : erc6909TransferFrom556 fork σ A I g sel k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, _, _, hm, r1147⟩ := erc6909TransferFromX_toAllowance hcs hsenderNe hopZero h
  rw [transferFromCurrentAllowanceWord_eq σ g A hcs] at hnotmax hlt
  exact erc6909Spend1147Insufficient r1147 hm hcs (transferFromCallerWord_canonical I) hnotmax
    hlt (by rd_stack)

/-- The allowance debit halts at its `SSTORE` in static mode. -/
theorem erc6909TransferFromX_allowanceDebit_static {k C : ℕ}
    (hcs : (transferFromSenderWord I).toNat < EVM.addressModulus)
    (hsenderNe : transferFromSenderWord I ≠ transferFromCallerWord I)
    (hopZero : transferFromOperatorWord (initState σ g A I) I = ⟨0⟩)
    (hnotmax : (transferFromCurrentAllowanceWord (initState σ g A I) I).toNat <
      UInt256.size - 1)
    (henough : (transferFromAmountWord I).toNat ≤
      (transferFromCurrentAllowanceWord (initState σ g A I) I).toNat)
    (hpf : I.perm = false)
    (h : erc6909TransferFrom556 fork σ A I g sel k C) :
    RDstatic fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, _, _, hm, r1147⟩ := erc6909TransferFromX_toAllowance hcs hsenderNe hopZero h
  rw [transferFromCurrentAllowanceWord_eq σ g A hcs] at hnotmax henough
  exact erc6909Spend1147Static r1147 hm hcs (transferFromCallerWord_canonical I) hnotmax
    henough hpf (by rd_stack)

/-- A finite allowance covering `amount` is debited. -/
theorem erc6909TransferFromX_allowanceDebit_to637 {k C : ℕ}
    (hcs : (transferFromSenderWord I).toNat < EVM.addressModulus)
    (hsenderNe : transferFromSenderWord I ≠ transferFromCallerWord I)
    (hopZero : transferFromOperatorWord (initState σ g A I) I = ⟨0⟩)
    (hnotmax : (transferFromCurrentAllowanceWord (initState σ g A I) I).toNat <
      UInt256.size - 1)
    (henough : (transferFromAmountWord I).toNat ≤
      (transferFromCurrentAllowanceWord (initState σ g A I) I).toNat)
    (hperm : I.perm = true)
    (h : erc6909TransferFrom556 fork σ A I g sel k C) :
    ∃ mem aw k' C', erc6909Mem mem ∧ erc6909TransferFrom637 fork σ
      (sstoreAccountMap I.codeOwner σ (transferFromAllowanceSlotI I)
        (transferFromAllowanceDebitWord (initState σ g A I) I)) A I g sel mem aw k' C' := by
  obtain ⟨_, _, _, _, hm, r1147⟩ := erc6909TransferFromX_toAllowance hcs hsenderNe hopZero h
  rw [← transferFromAllowanceAcc_eq σ g A hcs henough]
  rw [transferFromCurrentAllowanceWord_eq σ g A hcs] at hnotmax henough
  exact erc6909Spend1147Debit r1147 hm hcs (transferFromCallerWord_canonical I) hnotmax
    henough hperm (by jump_dest) (by rd_stack)

end

/-! ## From 637: `_transfer` and the `true` return -/

section
variable {σ σ' : AccountMap} {A : Substate} {I : ExecutionEnv} {g : Sat256} {sel : UInt256}
  {mem : ByteArray} {aw : UInt256} {k C : ℕ}

open erc6909BenchBlocks in
/-- `_transfer` reverts with `ERC6909InvalidSender(0)`. -/
theorem erc6909TransferFrom637_senderZero
    (h : erc6909TransferFrom637 fork σ σ' A I g sel mem aw k C)
    (hsz : transferFromSenderWord I = ⟨0⟩) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) :=
  erc6909Transfer661SenderZero (erc6909Bench_block_637 (by rd_stack) h) hsz (by rd_stack)

open erc6909BenchBlocks in
/-- `_transfer` reverts with `ERC6909InvalidReceiver(0)`. -/
theorem erc6909TransferFrom637_receiverZero
    (h : erc6909TransferFrom637 fork σ σ' A I g sel mem aw k C)
    (hcs : (transferFromSenderWord I).toNat < EVM.addressModulus)
    (hsnz : transferFromSenderWord I ≠ ⟨0⟩) (hrz : transferFromReceiverWord I = ⟨0⟩) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) :=
  erc6909Transfer661ReceiverZero (erc6909Bench_block_637 (by rd_stack) h) hcs hsnz hrz
    (by rd_stack)

open erc6909BenchBlocks in
/-- `_update` reverts with `ERC6909InsufficientBalance`. -/
theorem erc6909TransferFrom637_insufficient
    (h : erc6909TransferFrom637 fork σ σ' A I g sel mem aw k C)
    (hcs : (transferFromSenderWord I).toNat < EVM.addressModulus)
    (hcr : (transferFromReceiverWord I).toNat < EVM.addressModulus)
    (hsnz : transferFromSenderWord I ≠ ⟨0⟩) (hrnz : transferFromReceiverWord I ≠ ⟨0⟩)
    (hlt : (transferFromSenderBalanceWord (initState σ' g A I) I).toNat <
      (transferFromAmountWord I).toNat) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  rw [transferFromSenderBalanceWord_eq σ' g A hcs] at hlt
  exact erc6909Transfer661Insufficient (erc6909Bench_block_637 (by rd_stack) h) hcs hsnz hcr
    hrnz hlt (by rd_stack)

open erc6909BenchBlocks in
/-- `_update` halts at the debit's `SSTORE` in static mode. -/
theorem erc6909TransferFrom637_static
    (h : erc6909TransferFrom637 fork σ σ' A I g sel mem aw k C) (hm : erc6909Mem mem)
    (hcs : (transferFromSenderWord I).toNat < EVM.addressModulus)
    (hcr : (transferFromReceiverWord I).toNat < EVM.addressModulus)
    (hsnz : transferFromSenderWord I ≠ ⟨0⟩) (hrnz : transferFromReceiverWord I ≠ ⟨0⟩)
    (henough : (transferFromAmountWord I).toNat ≤
      (transferFromSenderBalanceWord (initState σ' g A I) I).toNat)
    (hpf : I.perm = false) :
    RDstatic fork erc6909BenchBytecode g (initState σ g A I) := by
  rw [transferFromSenderBalanceWord_eq σ' g A hcs] at henough
  exact erc6909Transfer661Static (erc6909Bench_block_637 (by rd_stack) h) hm hcs hsnz hcr hrnz
    henough hpf (by rd_stack)

open erc6909BenchBlocks in
/-- `_update`'s credit overflows and reverts with `Panic(0x11)`. -/
theorem erc6909TransferFrom637_overflow
    (h : erc6909TransferFrom637 fork σ σ' A I g sel mem aw k C) (hm : erc6909Mem mem)
    (hcs : (transferFromSenderWord I).toNat < EVM.addressModulus)
    (hcr : (transferFromReceiverWord I).toNat < EVM.addressModulus)
    (hsnz : transferFromSenderWord I ≠ ⟨0⟩) (hrnz : transferFromReceiverWord I ≠ ⟨0⟩)
    (henough : (transferFromAmountWord I).toNat ≤
      (transferFromSenderBalanceWord (initState σ' g A I) I).toNat)
    (hover : UInt256.size ≤ transferFromTailReceiverCreditNat (initState σ' g A I) I)
    (hperm : I.perm = true) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  rw [transferFromTailReceiverCreditNat_eq hcs hcr henough] at hover
  rw [transferFromSenderBalanceWord_eq σ' g A hcs] at henough
  exact erc6909Transfer661Overflow (erc6909Bench_block_637 (by rd_stack) h) hm hcs hsnz hcr
    hrnz henough hover hperm (by rd_stack)

open erc6909BenchBlocks in
/-- `_transfer` debits the sender, credits the receiver, emits `Transfer`, and `transferFrom`
    returns `true` (blocks 637, `_transfer`, 649, 193, 165). -/
theorem erc6909TransferFrom637_success
    (h : erc6909TransferFrom637 fork σ σ' A I g sel mem aw k C) (hm : erc6909Mem mem)
    (hcs : (transferFromSenderWord I).toNat < EVM.addressModulus)
    (hcr : (transferFromReceiverWord I).toNat < EVM.addressModulus)
    (hsnz : transferFromSenderWord I ≠ ⟨0⟩) (hrnz : transferFromReceiverWord I ≠ ⟨0⟩)
    (henough : (transferFromAmountWord I).toNat ≤
      (transferFromSenderBalanceWord (initState σ' g A I) I).toNat)
    (hfit : transferFromTailReceiverCreditNat (initState σ' g A I) I < UInt256.size)
    (hperm : I.perm = true) :
    RDret fork erc6909BenchBytecode g (initState σ g A I)
      (sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner σ' (transferFromSenderBalanceSlot I)
          (transferFromTailSenderDebitWord (initState σ' g A I) I))
        (transferFromReceiverBalanceSlot I)
        (transferFromTailReceiverCreditWord (initState σ' g A I) I))
      (UInt256.toByteArray (⟨1⟩ : UInt256)) := by
  have hfit' := hfit
  rw [transferFromTailReceiverCreditNat_eq hcs hcr henough] at hfit'
  have henough' := henough
  rw [transferFromSenderBalanceWord_eq σ' g A hcs] at henough'
  obtain ⟨_, _, _, _, hm', r649⟩ := erc6909Transfer661 (erc6909Bench_block_637 (by rd_stack) h)
    hm hcs hsnz hcr hrnz henough' hfit' hperm (by jump_dest) (by rd_stack)
  have r := erc6909ReturnBool193_192 (erc6909Bench_block_649 (by rd_stack) (by jump_dest) r649)
    hm' (by rd_stack)
  rwa [show UInt256.isZero (UInt256.isZero (UInt256.ofNat 1)) = ⟨1⟩ by decide,
    transferFromTailAcc_eq hcs hcr henough hfit] at r

end

end OpenZeppelinBench.ERC6909
