import Examples.VyperERC20.TransferFromBase

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false

namespace VyperERC20

/-! ## Bytecode side: the block summaries of `transferFrom` -/

/-- The checked allowance subtraction, in the form the summaries compute it. -/
theorem transferFromAllowanceDebit_raw {σ A I} {g : Sat256}
    (hallowance : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord (initState σ g A I) I).toNat) :
    UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I) =
      transferFromAllowanceDebitWord (initState σ g A I) I := by
  rw [transferFromCurrentAllowanceRaw_initState (A := A) (g := g)]
  apply u256_inj
  rw [usub_toNat hallowance]
  unfold transferFromAllowanceDebitWord
  exact (ulit_toNat' _ (lt_of_le_of_lt (Nat.sub_le _ _)
    (transferFromCurrentAllowanceWord (initState σ g A I) I).val.isLt)).symm

/-- The checked balance subtraction, in the form the summaries compute it. -/
theorem transferFromBalanceDebit_raw {σ A I} {g : Sat256}
    (hallowance : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord (initState σ g A I) I).toNat)
    (hbalanceDebit : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord
        (transferFromAfterAllowanceState (initState σ g A I) I) I).toNat) :
    UInt256.sub (transferFromFromBalanceRawAfterAllowance σ I
        (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I)))
      (transferFromValueWord I) =
      transferFromBalanceDebitWord (transferFromAfterAllowanceState (initState σ g A I) I) I := by
  rw [transferFromAllowanceDebit_raw hallowance, transferFromFromBalanceRawAfterAllowance_initState]
  apply u256_inj
  rw [usub_toNat hbalanceDebit]
  unfold transferFromBalanceDebitWord
  exact (ulit_toNat' _ (lt_of_le_of_lt (Nat.sub_le _ _)
    (transferFromFromBalanceWord
      (transferFromAfterAllowanceState (initState σ g A I) I) I).val.isLt)).symm

/-- The allowance-debit block (pc 461) up to its `SSTORE`, which halts in static mode: the first
    steps of the generated summary `vyperERC20_block_461_fallthrough`. -/
theorem transferFromStatic461 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256}
    {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hperm : ee.perm = false)
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 461) (x0 :: x1 :: x2 :: R) mem aw
      rdata σ k C) :
    RDstatic fork vyperERC20Bytecode g s0 := by
  let r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code (t := 331) rfl).drop 90 461 rfl
  have r1 := r0.swap1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 1) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (UInt256.ofNat 64) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := RD.genMload r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 32) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := RD.genMstore r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push0 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := RD.genMstore r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 64) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.push0 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := RD.genKeccak256 r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup1 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.caller d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 32) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := RD.genMstore r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push0 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := RD.genMstore r19 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 64) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.push0 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := RD.genKeccak256 r22 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.swap1 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.pop d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  exact RD.sstoreStatic r25 hperm d25.head (by evm_ov)

open vyperERC20Blocks

theorem erc20TransferFromX_insufficientAllowanceFromEntry {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hsz100 : 100 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus)
    (hlt : (transferFromCurrentAllowanceWord (initState σ g A I) I).toNat <
      (transferFromValueWord I).toNat)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨331⟩
      [transferFromSelectorWord] transferFromDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev fork vyperERC20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  have hF : (uInt256OfByteArray (I.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toNat <
      EVM.addressModulus := hcanonFrom
  have hT : (uInt256OfByteArray (I.calldata.readBytes (UInt256.ofNat 36).toNat 32)).toNat <
      EVM.addressModulus := hcanonTo
  have hO := addrWord_canonical I.source
  have r1 := vyperERC20_block_331_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20_block_343_fallthrough (by rd_stack) (guard_ok hwv hsz100 hsize) r1
  have r3 := vyperERC20_block_353_fallthrough (by rd_stack)
    (by exact u256_shiftRight160_zero_of_lt _ hF) r2
  have r4 := vyperERC20_block_364_fallthrough (by rd_stack)
    (by exact u256_shiftRight160_zero_of_lt _ hT) r3
  simp only [rd_block] at r4
  have hlt' : (transferFromCurrentAllowanceRaw σ I).toNat < (transferFromValueWord I).toNat := by
    rw [transferFromCurrentAllowanceRaw_initState (A := A) (g := g)]; exact hlt
  have hne : UInt256.lt (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I) ≠ ⟨0⟩ := by
    rw [ult_one hlt']; decide
  obtain ⟨_, _, r5⟩ := vyperERC20_block_378_taken (by rd_stack)
    (by mem_simp [transferFromDispatchMem_size]; exact hne) r4
  exact vyperERC20_block_801 (by rd_stack) r5
theorem erc20TransferFromX_insufficientBalanceFromEntry {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hsz100 : 100 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus)
    (hallowance : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord (initState σ g A I) I).toNat)
    (hlt : (transferFromFromBalanceWord (initState σ g A I) I).toNat <
      (transferFromValueWord I).toNat)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨331⟩
      [transferFromSelectorWord] transferFromDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev fork vyperERC20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  have hF : (uInt256OfByteArray (I.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toNat <
      EVM.addressModulus := hcanonFrom
  have hT : (uInt256OfByteArray (I.calldata.readBytes (UInt256.ofNat 36).toNat 32)).toNat <
      EVM.addressModulus := hcanonTo
  have hO := addrWord_canonical I.source
  have r1 := vyperERC20_block_331_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20_block_343_fallthrough (by rd_stack) (guard_ok hwv hsz100 hsize) r1
  have r3 := vyperERC20_block_353_fallthrough (by rd_stack)
    (by exact u256_shiftRight160_zero_of_lt _ hF) r2
  have r4 := vyperERC20_block_364_fallthrough (by rd_stack)
    (by exact u256_shiftRight160_zero_of_lt _ hT) r3
  simp only [rd_block] at r4
  have hA : (transferFromValueWord I).toNat ≤ (transferFromCurrentAllowanceRaw σ I).toNat := by
    rw [transferFromCurrentAllowanceRaw_initState (A := A) (g := g)]; exact hallowance
  obtain ⟨_, _, r5⟩ := vyperERC20_block_378_fallthrough (by rd_stack)
    (by mem_simp [transferFromDispatchMem_size]; exact ult_zero hA) r4
  simp only [rd_block] at r5
  mem_simp [transferFromDispatchMem_size] at r5
  have hlt' : (transferFromFromBalanceRaw σ I).toNat < (transferFromValueWord I).toNat := by
    rw [transferFromFromBalanceRaw_initState (A := A) (g := g)]; exact hlt
  have hne : UInt256.lt (transferFromFromBalanceRaw σ I) (transferFromValueWord I) ≠ ⟨0⟩ := by
    rw [ult_one hlt']; decide
  obtain ⟨_, _, r6⟩ := vyperERC20_block_423_taken (by rd_stack)
    (by mem_simp [transferFromDispatchMem_size]; exact hne) r5
  exact vyperERC20_block_801 (by rd_stack) r6
theorem erc20TransferFromX_balanceDebitUnderflowFromEntry {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true)
    (hsz100 : 100 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus)
    (hallowance : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord (initState σ g A I) I).toNat)
    (hbalance : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord (initState σ g A I) I).toNat)
    (hltDebit : (transferFromFromBalanceWord
      (transferFromAfterAllowanceState (initState σ g A I) I) I).toNat <
      (transferFromValueWord I).toNat)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨331⟩
      [transferFromSelectorWord] transferFromDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev fork vyperERC20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  have hF : (uInt256OfByteArray (I.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toNat <
      EVM.addressModulus := hcanonFrom
  have hT : (uInt256OfByteArray (I.calldata.readBytes (UInt256.ofNat 36).toNat 32)).toNat <
      EVM.addressModulus := hcanonTo
  have hO := addrWord_canonical I.source
  have r1 := vyperERC20_block_331_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20_block_343_fallthrough (by rd_stack) (guard_ok hwv hsz100 hsize) r1
  have r3 := vyperERC20_block_353_fallthrough (by rd_stack)
    (by exact u256_shiftRight160_zero_of_lt _ hF) r2
  have r4 := vyperERC20_block_364_fallthrough (by rd_stack)
    (by exact u256_shiftRight160_zero_of_lt _ hT) r3
  simp only [rd_block] at r4
  have hA : (transferFromValueWord I).toNat ≤ (transferFromCurrentAllowanceRaw σ I).toNat := by
    rw [transferFromCurrentAllowanceRaw_initState (A := A) (g := g)]; exact hallowance
  have hB : (transferFromValueWord I).toNat ≤ (transferFromFromBalanceRaw σ I).toNat := by
    rw [transferFromFromBalanceRaw_initState (A := A) (g := g)]; exact hbalance
  have hsubA : (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I)).toNat ≤
      (transferFromCurrentAllowanceRaw σ I).toNat := by
    rw [usub_toNat hA]; exact Nat.sub_le _ _
  have hDA := transferFromAllowanceDebit_raw (σ := σ) (A := A) (I := I) (g := g) hallowance
  obtain ⟨_, _, r5⟩ := vyperERC20_block_378_fallthrough (by rd_stack)
    (by mem_simp [transferFromDispatchMem_size]; exact ult_zero hA) r4
  simp only [rd_block] at r5
  mem_simp [transferFromDispatchMem_size] at r5
  obtain ⟨_, _, r6⟩ := vyperERC20_block_423_fallthrough (by rd_stack)
    (by mem_simp [transferFromDispatchMem_size]; exact ult_zero hB) r5
  simp only [rd_block] at r6
  mem_simp [transferFromDispatchMem_size] at r6
  have r7 := vyperERC20_block_445_fallthrough (by rd_stack)
    (by mem_simp [transferFromDispatchMem_size]; exact ugt_zero hsubA) r6
  simp only [rd_block] at r7
  mem_simp [transferFromDispatchMem_size] at r7
  have hlt' : (transferFromFromBalanceRawAfterAllowance σ I
      (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I))).toNat <
      (transferFromValueWord I).toNat := by
    rw [hDA, transferFromFromBalanceRawAfterAllowance_initState]; exact hltDebit
  have hne : UInt256.gt (UInt256.sub (transferFromFromBalanceRawAfterAllowance σ I
      (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I)))
      (transferFromValueWord I)) (transferFromFromBalanceRawAfterAllowance σ I
      (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I))) ≠ ⟨0⟩ :=
    by
      have hv : (transferFromValueWord I).toNat < UInt256.size := (transferFromValueWord I).val.isLt
      rw [ugt_one (by rw [usub_toNat_underflow hlt']; omega)]
      decide
  obtain ⟨_, _, r8⟩ := vyperERC20_block_461_taken (by rd_stack) hperm
    (by mem_simp [transferFromDispatchMem_size]; exact hne) r7
  exact vyperERC20_block_801 (by rd_stack) r8
theorem erc20X_transferFromRuntimeEntry {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true)
    (hsz100 : 100 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus)
    (hallowance : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord (initState σ g A I) I).toNat)
    (hbalance : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord (initState σ g A I) I).toNat)
    (hbalanceDebit : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord
        (transferFromAfterAllowanceState (initState σ g A I) I) I).toNat)
    (hfit : transferFromNewToNat (initState σ g A I) I < UInt256.size)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨331⟩
      [transferFromSelectorWord] transferFromDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDret fork vyperERC20Bytecode g (initState σ g A I)
      (sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner
          (sstoreAccountMap I.codeOwner σ (transferFromAllowanceSlotI I)
            (transferFromAllowanceDebitWord (initState σ g A I) I))
          (transferFromFromSlot I)
          (transferFromBalanceDebitWord
            (transferFromAfterAllowanceState (initState σ g A I) I) I))
        (transferFromToSlot I) (transferFromNewToWord (initState σ g A I) I))
      (UInt256.toByteArray (⟨1⟩ : UInt256)) := by
  obtain ⟨_, _, r0⟩ := hreach
  have hF : (uInt256OfByteArray (I.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toNat <
      EVM.addressModulus := hcanonFrom
  have hT : (uInt256OfByteArray (I.calldata.readBytes (UInt256.ofNat 36).toNat 32)).toNat <
      EVM.addressModulus := hcanonTo
  have hO := addrWord_canonical I.source
  have r1 := vyperERC20_block_331_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20_block_343_fallthrough (by rd_stack) (guard_ok hwv hsz100 hsize) r1
  have r3 := vyperERC20_block_353_fallthrough (by rd_stack)
    (by exact u256_shiftRight160_zero_of_lt _ hF) r2
  have r4 := vyperERC20_block_364_fallthrough (by rd_stack)
    (by exact u256_shiftRight160_zero_of_lt _ hT) r3
  simp only [rd_block] at r4
  have hA : (transferFromValueWord I).toNat ≤ (transferFromCurrentAllowanceRaw σ I).toNat := by
    rw [transferFromCurrentAllowanceRaw_initState (A := A) (g := g)]; exact hallowance
  have hB : (transferFromValueWord I).toNat ≤ (transferFromFromBalanceRaw σ I).toNat := by
    rw [transferFromFromBalanceRaw_initState (A := A) (g := g)]; exact hbalance
  have hsubA : (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I)).toNat ≤
      (transferFromCurrentAllowanceRaw σ I).toNat := by
    rw [usub_toNat hA]; exact Nat.sub_le _ _
  have hDA := transferFromAllowanceDebit_raw (σ := σ) (A := A) (I := I) (g := g) hallowance
  have hBD : (transferFromValueWord I).toNat ≤ (transferFromFromBalanceRawAfterAllowance σ I
      (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I))).toNat := by
    rw [hDA, transferFromFromBalanceRawAfterAllowance_initState]; exact hbalanceDebit
  have hsubB : (UInt256.sub (transferFromFromBalanceRawAfterAllowance σ I
      (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I)))
      (transferFromValueWord I)).toNat ≤ (transferFromFromBalanceRawAfterAllowance σ I
      (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I))).toNat := by
    rw [usub_toNat hBD]; exact Nat.sub_le _ _
  have hDB := transferFromBalanceDebit_raw (σ := σ) (A := A) (I := I) (g := g) hallowance
    hbalanceDebit
  have hto : transferFromToBalanceRawAfterBalance σ I
      (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I))
      (UInt256.sub (transferFromFromBalanceRawAfterAllowance σ I
        (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I)))
        (transferFromValueWord I)) = transferFromToBalanceWord (initState σ g A I) I := by
    rw [hDB, hDA]; exact transferFromToBalanceRawAfterBalance_initState
  have hfit' : (transferFromToBalanceRawAfterBalance σ I
      (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I))
      (UInt256.sub (transferFromFromBalanceRawAfterAllowance σ I
        (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I)))
        (transferFromValueWord I))).toNat + (transferFromValueWord I).toNat < UInt256.size := by
    rw [hto]; exact hfit
  have hcredit : UInt256.lt (transferFromToBalanceRawAfterBalance σ I
      (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I))
      (UInt256.sub (transferFromFromBalanceRawAfterAllowance σ I
        (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I)))
        (transferFromValueWord I)) + transferFromValueWord I) (transferFromToBalanceRawAfterBalance σ I
      (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I))
      (UInt256.sub (transferFromFromBalanceRawAfterAllowance σ I
        (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I)))
        (transferFromValueWord I))) = ⟨0⟩ :=
    ult_zero (by rw [uadd_toNat, Nat.mod_eq_of_lt hfit']; exact Nat.le_add_right _ _)
  have hnew : transferFromToBalanceRawAfterBalance σ I
      (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I))
      (UInt256.sub (transferFromFromBalanceRawAfterAllowance σ I
        (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I)))
        (transferFromValueWord I)) + transferFromValueWord I =
      transferFromNewToWord (initState σ g A I) I := by
    apply u256_inj
    rw [uadd_toNat, Nat.mod_eq_of_lt hfit', transferFromNewToWord_toNat _ I hfit,
      transferFromNewToNat, hto]
  obtain ⟨_, _, r5⟩ := vyperERC20_block_378_fallthrough (by rd_stack)
    (by mem_simp [transferFromDispatchMem_size]; exact ult_zero hA) r4
  simp only [rd_block] at r5
  mem_simp [transferFromDispatchMem_size] at r5
  obtain ⟨_, _, r6⟩ := vyperERC20_block_423_fallthrough (by rd_stack)
    (by mem_simp [transferFromDispatchMem_size]; exact ult_zero hB) r5
  simp only [rd_block] at r6
  mem_simp [transferFromDispatchMem_size] at r6
  have r7 := vyperERC20_block_445_fallthrough (by rd_stack)
    (by mem_simp [transferFromDispatchMem_size]; exact ugt_zero hsubA) r6
  simp only [rd_block] at r7
  mem_simp [transferFromDispatchMem_size] at r7
  obtain ⟨_, _, r8⟩ := vyperERC20_block_461_fallthrough (by rd_stack) hperm
    (by mem_simp [transferFromDispatchMem_size]; exact ugt_zero hsubB) r7
  simp only [rd_block] at r8
  mem_simp [transferFromDispatchMem_size] at r8
  obtain ⟨_, _, r9⟩ := vyperERC20_block_521_fallthrough (by rd_stack) hperm
    (by mem_simp [transferFromDispatchMem_size]; exact hcredit) r8
  simp only [rd_block] at r9
  have r10 := vyperERC20_block_556 (by rd_stack) hperm r9
  mem_simp [transferFromDispatchMem_size] at r10
  rw [← hnew, ← hDB, ← hDA]
  exact r10
theorem erc20TransferFromX_overflow {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true)
    (hsz100 : 100 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus)
    (hallowance : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord (initState σ g A I) I).toNat)
    (hbalance : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord (initState σ g A I) I).toNat)
    (hbalanceDebit : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord
        (transferFromAfterAllowanceState (initState σ g A I) I) I).toNat)
    (hover : UInt256.size ≤ transferFromNewToNat (initState σ g A I) I)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨331⟩
      [transferFromSelectorWord] transferFromDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev fork vyperERC20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  have hF : (uInt256OfByteArray (I.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toNat <
      EVM.addressModulus := hcanonFrom
  have hT : (uInt256OfByteArray (I.calldata.readBytes (UInt256.ofNat 36).toNat 32)).toNat <
      EVM.addressModulus := hcanonTo
  have hO := addrWord_canonical I.source
  have r1 := vyperERC20_block_331_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20_block_343_fallthrough (by rd_stack) (guard_ok hwv hsz100 hsize) r1
  have r3 := vyperERC20_block_353_fallthrough (by rd_stack)
    (by exact u256_shiftRight160_zero_of_lt _ hF) r2
  have r4 := vyperERC20_block_364_fallthrough (by rd_stack)
    (by exact u256_shiftRight160_zero_of_lt _ hT) r3
  simp only [rd_block] at r4
  have hA : (transferFromValueWord I).toNat ≤ (transferFromCurrentAllowanceRaw σ I).toNat := by
    rw [transferFromCurrentAllowanceRaw_initState (A := A) (g := g)]; exact hallowance
  have hB : (transferFromValueWord I).toNat ≤ (transferFromFromBalanceRaw σ I).toNat := by
    rw [transferFromFromBalanceRaw_initState (A := A) (g := g)]; exact hbalance
  have hsubA : (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I)).toNat ≤
      (transferFromCurrentAllowanceRaw σ I).toNat := by
    rw [usub_toNat hA]; exact Nat.sub_le _ _
  have hDA := transferFromAllowanceDebit_raw (σ := σ) (A := A) (I := I) (g := g) hallowance
  have hBD : (transferFromValueWord I).toNat ≤ (transferFromFromBalanceRawAfterAllowance σ I
      (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I))).toNat := by
    rw [hDA, transferFromFromBalanceRawAfterAllowance_initState]; exact hbalanceDebit
  have hsubB : (UInt256.sub (transferFromFromBalanceRawAfterAllowance σ I
      (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I)))
      (transferFromValueWord I)).toNat ≤ (transferFromFromBalanceRawAfterAllowance σ I
      (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I))).toNat := by
    rw [usub_toNat hBD]; exact Nat.sub_le _ _
  have hDB := transferFromBalanceDebit_raw (σ := σ) (A := A) (I := I) (g := g) hallowance
    hbalanceDebit
  have hto : transferFromToBalanceRawAfterBalance σ I
      (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I))
      (UInt256.sub (transferFromFromBalanceRawAfterAllowance σ I
        (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I)))
        (transferFromValueWord I)) = transferFromToBalanceWord (initState σ g A I) I := by
    rw [hDB, hDA]; exact transferFromToBalanceRawAfterBalance_initState
  have hcredit : UInt256.lt (transferFromToBalanceRawAfterBalance σ I
      (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I))
      (UInt256.sub (transferFromFromBalanceRawAfterAllowance σ I
        (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I)))
        (transferFromValueWord I)) + transferFromValueWord I) (transferFromToBalanceRawAfterBalance σ I
      (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I))
      (UInt256.sub (transferFromFromBalanceRawAfterAllowance σ I
        (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I)))
        (transferFromValueWord I))) = ⟨1⟩ := by
    rw [u256_add_comm]
    exact constructorCheckedAddOverflowLt _ _ (by rw [hto]; exact hover)
  have hne : UInt256.lt (transferFromToBalanceRawAfterBalance σ I
      (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I))
      (UInt256.sub (transferFromFromBalanceRawAfterAllowance σ I
        (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I)))
        (transferFromValueWord I)) + transferFromValueWord I) (transferFromToBalanceRawAfterBalance σ I
      (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I))
      (UInt256.sub (transferFromFromBalanceRawAfterAllowance σ I
        (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I)))
        (transferFromValueWord I))) ≠ ⟨0⟩ := by
    rw [hcredit]; decide
  obtain ⟨_, _, r5⟩ := vyperERC20_block_378_fallthrough (by rd_stack)
    (by mem_simp [transferFromDispatchMem_size]; exact ult_zero hA) r4
  simp only [rd_block] at r5
  mem_simp [transferFromDispatchMem_size] at r5
  obtain ⟨_, _, r6⟩ := vyperERC20_block_423_fallthrough (by rd_stack)
    (by mem_simp [transferFromDispatchMem_size]; exact ult_zero hB) r5
  simp only [rd_block] at r6
  mem_simp [transferFromDispatchMem_size] at r6
  have r7 := vyperERC20_block_445_fallthrough (by rd_stack)
    (by mem_simp [transferFromDispatchMem_size]; exact ugt_zero hsubA) r6
  simp only [rd_block] at r7
  mem_simp [transferFromDispatchMem_size] at r7
  obtain ⟨_, _, r8⟩ := vyperERC20_block_461_fallthrough (by rd_stack) hperm
    (by mem_simp [transferFromDispatchMem_size]; exact ugt_zero hsubB) r7
  simp only [rd_block] at r8
  mem_simp [transferFromDispatchMem_size] at r8
  obtain ⟨_, _, r9⟩ := vyperERC20_block_521_taken (by rd_stack) hperm
    (by mem_simp [transferFromDispatchMem_size]; exact hne) r8
  exact vyperERC20_block_801 (by rd_stack) r9
/-- Static mode: the run halts at the allowance `SSTORE`. -/
theorem erc20X_transferFromStatic {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hpf : I.perm = false)
    (hsz100 : 100 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus)
    (hallowance : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord (initState σ g A I) I).toNat)
    (hbalance : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord (initState σ g A I) I).toNat)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨331⟩
      [transferFromSelectorWord] transferFromDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDstatic fork vyperERC20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  have hF : (uInt256OfByteArray (I.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toNat <
      EVM.addressModulus := hcanonFrom
  have hT : (uInt256OfByteArray (I.calldata.readBytes (UInt256.ofNat 36).toNat 32)).toNat <
      EVM.addressModulus := hcanonTo
  have hO := addrWord_canonical I.source
  have r1 := vyperERC20_block_331_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20_block_343_fallthrough (by rd_stack) (guard_ok hwv hsz100 hsize) r1
  have r3 := vyperERC20_block_353_fallthrough (by rd_stack)
    (by exact u256_shiftRight160_zero_of_lt _ hF) r2
  have r4 := vyperERC20_block_364_fallthrough (by rd_stack)
    (by exact u256_shiftRight160_zero_of_lt _ hT) r3
  simp only [rd_block] at r4
  have hA : (transferFromValueWord I).toNat ≤ (transferFromCurrentAllowanceRaw σ I).toNat := by
    rw [transferFromCurrentAllowanceRaw_initState (A := A) (g := g)]; exact hallowance
  have hB : (transferFromValueWord I).toNat ≤ (transferFromFromBalanceRaw σ I).toNat := by
    rw [transferFromFromBalanceRaw_initState (A := A) (g := g)]; exact hbalance
  have hsubA : (UInt256.sub (transferFromCurrentAllowanceRaw σ I) (transferFromValueWord I)).toNat ≤
      (transferFromCurrentAllowanceRaw σ I).toNat := by
    rw [usub_toNat hA]; exact Nat.sub_le _ _
  obtain ⟨_, _, r5⟩ := vyperERC20_block_378_fallthrough (by rd_stack)
    (by mem_simp [transferFromDispatchMem_size]; exact ult_zero hA) r4
  simp only [rd_block] at r5
  mem_simp [transferFromDispatchMem_size] at r5
  obtain ⟨_, _, r6⟩ := vyperERC20_block_423_fallthrough (by rd_stack)
    (by mem_simp [transferFromDispatchMem_size]; exact ult_zero hB) r5
  simp only [rd_block] at r6
  mem_simp [transferFromDispatchMem_size] at r6
  have r7 := vyperERC20_block_445_fallthrough (by rd_stack)
    (by mem_simp [transferFromDispatchMem_size]; exact ugt_zero hsubA) r6
  simp only [rd_block] at r7
  mem_simp [transferFromDispatchMem_size] at r7
  exact transferFromStatic461 (by rd_stack) hpf r7
theorem erc20TransferFromBodyCore
    {σ A I} {g : UInt256}
    (hcode : I.code = vyperERC20Bytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsize : I.calldata.size < UInt256.size)
    (hd : dispatchMsg erc20Contract I.calldata = some transferFromTransition)
    (hsel : ((⟨#[0x23, 0xb8, 0x72, 0xdd]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨331⟩
      [transferFromSelectorWord] transferFromDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    runtimeRefinementFor fork vyperERC20Config erc20Contract
      σ g A I := by
  have hsz4 := erc20TransferFromSelector_size hsel
  let evmE := initState σ (Sat256.ofUInt256 g) A I
  let evmS := evmE
  have hAllowance :
      transferFromCurrentAllowanceWord evmE I = transferFromCurrentAllowanceWord evmS I := rfl
  have hFromBalance :
      transferFromFromBalanceWord evmE I = transferFromFromBalanceWord evmS I := rfl
  have hAfterAllowanceFromBalance :
      transferFromFromBalanceWord (transferFromAfterAllowanceState evmE I) I =
        transferFromFromBalanceWord (transferFromAfterAllowanceState evmS I) I := rfl
  have hToBalance :
      transferFromToBalanceWord evmE I = transferFromToBalanceWord evmS I := rfl
  have hNewToNat : transferFromNewToNat evmE I = transferFromNewToNat evmS I := by
    rfl
  by_cases hsz100 : 100 ≤ I.calldata.size
  · by_cases hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus
    · by_cases hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus
      · have hdec := erc20Decode_transferFrom_ok (I := I) hsz100 hcanonFrom hcanonTo
        by_cases hallowance : (transferFromValueWord I).toNat ≤
            (transferFromCurrentAllowanceWord evmE I).toNat
        · by_cases hbalance : (transferFromValueWord I).toNat ≤
            (transferFromFromBalanceWord evmE I).toNat
          · by_cases hperm : I.perm = true
            swap
            · -- static mode: both sides halt at the allowance debit
              have hpf : I.perm = false := by simpa using hperm
              have hbody := erc20TransferFromBodyStatic (fork := fork) evmS I
                (by simp only [evmS, evmE, initState]; exact hwv)
                (by simpa [hAllowance] using hallowance)
                (by simpa [hFromBalance] using hbalance)
                (by simp only [evmS, evmE, initState]; exact hpf)
              exact (erc20X_transferFromStatic (g := Sat256.ofUInt256 g)
                  hwv hpf hsz100 hsize hcanonFrom hcanonTo
                  (by simpa [evmE] using hallowance)
                  (by simpa [evmE] using hbalance) hreach)
                |>.reEquivStaticHalt hcode hd hdec hbody
            by_cases hbalanceDebit : (transferFromValueWord I).toNat ≤
              (transferFromFromBalanceWord (transferFromAfterAllowanceState evmE I) I).toNat
            · by_cases hfit : transferFromNewToNat evmE I < UInt256.size
              · have hallowanceS :
                    (transferFromValueWord I).toNat ≤
                      (transferFromCurrentAllowanceWord evmS I).toNat := by
                  simpa [hAllowance] using hallowance
                have hbalanceS :
                    (transferFromValueWord I).toNat ≤
                      (transferFromFromBalanceWord evmS I).toNat := by
                  simpa [hFromBalance] using hbalance
                have hbalanceDebitS :
                    (transferFromValueWord I).toNat ≤
                      (transferFromFromBalanceWord
                        (transferFromAfterAllowanceState evmS I) I).toNat := by
                  simpa [hAfterAllowanceFromBalance] using hbalanceDebit
                have hbody := erc20TransferFromBodyReturns (fork := fork) (hperm := by assumption) evmS I
                  (by simp only [evmS, initState]; exact hwv)
                  hallowanceS hbalanceS hbalanceDebitS
                  (by simpa [hNewToNat] using hfit)
                exact (erc20X_transferFromRuntimeEntry (g := Sat256.ofUInt256 g)
                    hwv hperm hsz100 hsize hcanonFrom hcanonTo
                    (by simpa [evmE] using hallowance)
                    (by simpa [evmE] using hbalance)
                    (by simpa [evmE] using hbalanceDebit)
                    (by simpa [evmE] using hfit) hreach)
                  |>.reEquivExecutionGen hcode hd hdec hbody
                    (by simp [evmE, evmS, initState, transferFromPostState,
                      transferFromAfterBalanceState, transferFromAfterAllowanceState,
                      transferFromAllowanceSlot, transferFromAllowanceSlotI,
                      storageStore_accountMap])
                    (returnEquiv_of_encode Reasoning.Theory.boolTrueReturnEncoding)
              · have hover : UInt256.size ≤ transferFromNewToNat evmE I := by
                  omega
                have hallowanceS :
                    (transferFromValueWord I).toNat ≤
                      (transferFromCurrentAllowanceWord evmS I).toNat := by
                  simpa [hAllowance] using hallowance
                have hbalanceS :
                    (transferFromValueWord I).toNat ≤
                      (transferFromFromBalanceWord evmS I).toNat := by
                  simpa [hFromBalance] using hbalance
                have hbalanceDebitS :
                    (transferFromValueWord I).toNat ≤
                      (transferFromFromBalanceWord
                        (transferFromAfterAllowanceState evmS I) I).toNat := by
                  simpa [hAfterAllowanceFromBalance] using hbalanceDebit
                have hbody := erc20TransferFromBodyReverts_overflow (fork := fork) (hperm := by assumption) evmS I
                  (by simp only [evmS, initState]; exact hwv)
                  hallowanceS hbalanceS hbalanceDebitS
                  (by simpa [hNewToNat] using hover)
                exact (erc20TransferFromX_overflow (g := Sat256.ofUInt256 g)
                    hwv hperm hsz100 hsize hcanonFrom hcanonTo
                    (by simpa [evmE] using hallowance)
                    (by simpa [evmE] using hbalance)
                    (by simpa [evmE] using hbalanceDebit)
                    (by simpa [evmE] using hover) hreach)
                  |>.reEquivExecutionRevert hcode hd hdec hbody
            · have hltDebit :
                  (transferFromFromBalanceWord (transferFromAfterAllowanceState evmE I) I).toNat <
                    (transferFromValueWord I).toNat := by
                omega
              have hbody := erc20TransferFromBodyReverts_balanceDebit (fork := fork) (hperm := by assumption) evmS I
                (by simp only [evmS, initState]; exact hwv)
                (by simpa [hAllowance] using hallowance)
                (by simpa [hFromBalance] using hbalance)
                (by simpa [hAfterAllowanceFromBalance] using hltDebit)
              exact (erc20TransferFromX_balanceDebitUnderflowFromEntry (g := Sat256.ofUInt256 g)
                  hwv hperm hsz100 hsize hcanonFrom hcanonTo
                  (by simpa [evmE] using hallowance)
                  (by simpa [evmE] using hbalance)
                  (by simpa [evmE] using hltDebit) hreach)
                |>.reEquivExecutionRevert hcode hd hdec hbody
          · have hlt : (transferFromFromBalanceWord evmE I).toNat <
                (transferFromValueWord I).toNat := by
              omega
            have hbody := erc20TransferFromBodyReverts_balance (fork := fork) evmS I
              (by simp only [evmS, initState]; exact hwv)
              (by simpa [hAllowance] using hallowance)
              (by simpa [hFromBalance] using hlt)
            exact (erc20TransferFromX_insufficientBalanceFromEntry (g := Sat256.ofUInt256 g)
                hwv hsz100 hsize hcanonFrom hcanonTo
                (by simpa [evmE] using hallowance)
                (by simpa [evmE] using hlt) hreach)
              |>.reEquivExecutionRevert hcode hd hdec hbody
        · have hlt :
              (transferFromCurrentAllowanceWord evmE I).toNat <
                (transferFromValueWord I).toNat := by
            omega
          have hbody := erc20TransferFromBodyReverts_allowance (fork := fork) evmS I
            (by simp only [evmS, initState]; exact hwv)
            (by simpa [hAllowance] using hlt)
          exact (erc20TransferFromX_insufficientAllowanceFromEntry (g := Sat256.ofUInt256 g)
              hwv hsz100 hsize hcanonFrom hcanonTo
              (by simpa [evmE] using hlt) hreach)
            |>.reEquivExecutionRevert hcode hd hdec hbody
      · have hdec := erc20Decode_transferFrom_none_noncanon_to (I := I) hsz100 hcanonFrom hcanonTo
        exact (erc20TransferFromX_noncanon_to (g := Sat256.ofUInt256 g)
            hwv hsz100 hsize hcanonFrom hcanonTo hreach)
          |>.reEquivDecodingFailed hcode hd hdec
    · have hdec := erc20Decode_transferFrom_none_noncanon_from (I := I) hsz100 hcanonFrom
      exact (erc20TransferFromX_noncanon_from (g := Sat256.ofUInt256 g)
          hwv hsz100 hsize hcanonFrom hreach)
        |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 100 := by
      omega
    have hdec := erc20Decode_transferFrom_none_short (I := I) hsz4 hshort
    exact (erc20TransferFromX_shortarg (g := Sat256.ofUInt256 g) hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hd hdec

end VyperERC20
