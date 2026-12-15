import Examples.OpenZeppelinBench.Ownable2Step.Storage
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace OpenZeppelinBench.Ownable2Step

open ownable2StepBenchBlocks

/-! ## `transferOwnership(address)` -/

abbrev transferOwnershipNewOwnerWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 4

abbrev transferOwnershipNewOwnerValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (transferOwnershipNewOwnerWord I).toNat)

def transferOwnershipPendingOwnerWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨1⟩ ⟨0⟩)

def transferOwnershipOwnerWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨0⟩ ⟨0⟩)

def transferOwnershipSetPendingWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  ownable2StepSetAddressWord (transferOwnershipPendingOwnerWord σ I)
    (transferOwnershipNewOwnerWord I)

def transferOwnershipAfterPendingMap (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner σ ⟨1⟩ (transferOwnershipSetPendingWord σ I)

def transferOwnershipStore (I : ExecutionEnv) : Store :=
  (∅ : Store).insert "newOwner" (transferOwnershipNewOwnerValue I)

def transferOwnershipAfterPendingState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨1⟩
      (ownable2StepSetAddressWord
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩)
        (transferOwnershipNewOwnerWord I))

theorem transferOwnershipAfterPendingState_accountMap (evm : EVM.State) (I : ExecutionEnv) :
    (transferOwnershipAfterPendingState evm I).accountMap =
      sstoreAccountMap evm.executionEnv.codeOwner evm.accountMap ⟨1⟩
        (ownable2StepSetAddressWord
          (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩)
          (transferOwnershipNewOwnerWord I)) := by
  simp [transferOwnershipAfterPendingState, storageStore_accountMap]

theorem transferOwnershipAfterPendingState_executionEnv (evm : EVM.State) (I : ExecutionEnv) :
    (transferOwnershipAfterPendingState evm I).executionEnv = evm.executionEnv := by
  simp [transferOwnershipAfterPendingState, storageStore_executionEnv]

theorem transferOwnershipStore_newOwner (I : ExecutionEnv) :
    (transferOwnershipStore I).get? "newOwner" = some (transferOwnershipNewOwnerValue I) := by
  rw [transferOwnershipStore, store_get_self]

theorem transferOwnershipStore_owner (I : ExecutionEnv) :
    (transferOwnershipStore I).get? "_owner" = none := by
  rw [transferOwnershipStore, store_get_ne _ _ (by decide)]
  simp

theorem transferOwnershipStore_pendingOwner (I : ExecutionEnv) :
    (transferOwnershipStore I).get? "_pendingOwner" = none := by
  rw [transferOwnershipStore, store_get_ne _ _ (by decide)]
  simp

theorem evalExpr_transferOwnership_owner (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := transferOwnershipStore I } evm
      (.storage ownerRef) =
      .ok (.address (AccountAddress.ofNat
        (UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩)
          solcAddrMask).toNat)) := by
  have her : evalStorageRef config { contract := contract, locals := transferOwnershipStore I } evm
      ownerRef = .ok { base := "_owner", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, ownerRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? contract.storage
      ({ base := "_owner", steps := [] } : EvaledStorageRef) = some (.elem .address) := by
    decide
  erw [evalExpr_storage_scalar (hbackend := rfl) (t := .address) (hbase := transferOwnershipStore_owner I)
    (her := her) (hty := hty) (hloc := by rfl), storageLocLoad_address_offset0]

theorem evalExpr_transferOwnership_sender (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := transferOwnershipStore I } evm sender =
      .ok (.address evm.executionEnv.source) := by
  simp [sender, evalExpr?, envValue, pure]

theorem evalExpr_transferOwnership_owner_eq_true (evm : EVM.State) (I : ExecutionEnv)
    (howner :
      UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩) solcAddrMask =
        ownable2StepSourceWord evm.executionEnv) :
    evalExpr? config { contract := contract, locals := transferOwnershipStore I } evm
      (.binary .eq (.storage ownerRef) sender) = .ok (.bool true) := by
  simp only [evalExpr?, evalExpr_transferOwnership_owner, evalExpr_transferOwnership_sender,
    bind, EvalResult.bind, evalBinaryOp?]
  rw [ownable2StepMaskedAddress_eq_source_of_word_eq (I := evm.executionEnv) howner]
  simp [BEq.beq]

theorem evalExpr_transferOwnership_owner_eq_false (evm : EVM.State) (I : ExecutionEnv)
    (howner :
      UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩) solcAddrMask ≠
        ownable2StepSourceWord evm.executionEnv) :
    evalExpr? config { contract := contract, locals := transferOwnershipStore I } evm
      (.binary .eq (.storage ownerRef) sender) = .ok (.bool false) := by
  simp only [evalExpr?, evalExpr_transferOwnership_owner, evalExpr_transferOwnership_sender,
    bind, EvalResult.bind, evalBinaryOp?]
  have haddr :
      AccountAddress.ofNat
          (UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩)
            solcAddrMask).toNat ≠ evm.executionEnv.source := by
    intro haddr
    exact howner (ownable2StepWord_eq_of_maskedAddress_eq_source haddr)
  rw [show ((.address (AccountAddress.ofNat
          (UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩)
            solcAddrMask).toNat) : Value) == .address evm.executionEnv.source) = false by
    simp [BEq.beq, haddr]]

theorem evalExpr_transferOwnership_newOwner (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := transferOwnershipStore I } evm
      (.var "newOwner") = .ok (transferOwnershipNewOwnerValue I) := by
  rw [evalExpr?, transferOwnershipStore_newOwner]
  rfl

theorem transferOwnershipAssignPending (evm : EVM.State) (I : ExecutionEnv)
    (hcanon : (transferOwnershipNewOwnerWord I).toNat < EVM.addressModulus) :
    assignStorageRef? config { contract := contract, locals := transferOwnershipStore I } evm
        .storage pendingOwnerRef (transferOwnershipNewOwnerValue I) =
      .ok ({ contract := contract, locals := transferOwnershipStore I },
        transferOwnershipAfterPendingState evm I) := by
  have her : evalStorageRef config { contract := contract, locals := transferOwnershipStore I } evm
      pendingOwnerRef = .ok { base := "_pendingOwner", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, pendingOwnerRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? contract.storage
      ({ base := "_pendingOwner", steps := [] } : EvaledStorageRef) =
      some (.elem .address) := by
    decide
  have hstore :
      storageLocStore evm (addrLoc ⟨1⟩) (transferOwnershipNewOwnerValue I) =
        some (transferOwnershipAfterPendingState evm I) := by
    simpa [transferOwnershipAfterPendingState, transferOwnershipNewOwnerValue] using!
      storageLocStore_address_offset0 evm ⟨1⟩
        (transferOwnershipNewOwnerWord I) hcanon
  exact assignStorageRef_storage_scalar_value (hbackend := rfl) (cfg := config)
    (stele := { contract := contract, locals := transferOwnershipStore I })
    (evm := evm) (evm' := transferOwnershipAfterPendingState evm I)
    (slot := pendingOwnerRef) (er := { base := "_pendingOwner", steps := [] })
    (ty := .elem .address) (loc := addrLoc ⟨1⟩)
    (value := transferOwnershipNewOwnerValue I)
    (hbase := transferOwnershipStore_pendingOwner I) (her := her) (hty := hty)
    (hloc := by rfl) (hleaf := Or.inl ⟨_, rfl⟩) (hstore := hstore)

theorem ownable2StepTransferOwnershipBodyReturns (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (howner :
      UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩) solcAddrMask =
        ownable2StepSourceWord evm.executionEnv)
    (hcanon : (transferOwnershipNewOwnerWord I).toNat < EVM.addressModulus)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork config contract evm (transferOwnershipStore I)
      transferOwnershipTransition.body
      (.returned { contract := contract, locals := transferOwnershipStore I }
        (transferOwnershipAfterPendingState evm I) none) := by
  refine ExecFuncBody.execBlockOK ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transferOwnership_owner_eq_true evm I howner)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := by first | assumption | exact Or.inr ‹_› | exact Or.inl rfl)
      (evalExpr_transferOwnership_newOwner evm I)
      (transferOwnershipAssignPending evm I hcanon)) ?_
  exact ExecBlock.nil

/-- Static mode: the body halts at the `_pendingOwner` write. -/
theorem ownable2StepTransferOwnershipBodyStatic (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (howner :
      UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩) solcAddrMask =
        ownable2StepSourceWord evm.executionEnv)
    (hcanon : (transferOwnershipNewOwnerWord I).toNat < EVM.addressModulus)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork config contract evm (transferOwnershipStore I)
      transferOwnershipTransition.body .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transferOwnership_owner_eq_true evm I howner)) ?_
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (evalExpr_transferOwnership_newOwner evm I)
      (transferOwnershipAssignPending evm I hcanon) hperm)

theorem ownable2StepTransferOwnershipBodyReverts_owner (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (howner :
      UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩) solcAddrMask ≠
        ownable2StepSourceWord evm.executionEnv) :
    ExecTransitionBody fork config contract evm (transferOwnershipStore I)
      transferOwnershipTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (evalExpr_transferOwnership_owner_eq_false evm I howner))

theorem ownable2StepTransferOwnershipSelector_size {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0xf2, 0xfd, 0xe3, 0x8b]⟩) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0xf2, 0xfd, 0xe3, 0x8b]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem ownable2StepDispatch_transferOwnership {cd : ByteArray}
    (hsel : ((⟨#[0xf2, 0xfd, 0xe3, 0x8b]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg contract cd = some transferOwnershipTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0xf2, 0xfd, 0xe3, 0x8b]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [acceptOwnershipTransition, ownerTransition, pendingOwnerTransition,
      renounceOwnershipTransition])
    (post := []) rfl rfl ?_ (by rw [selectorOf, transferOwnershipSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · rw [selectorOf, acceptOwnershipSelectorBytes, hcd]; decide
  · rw [selectorOf, ownerSelectorBytes, hcd]; decide
  · rw [selectorOf, pendingOwnerSelectorBytes, hcd]; decide
  · rw [selectorOf, renounceOwnershipSelectorBytes, hcd]; decide

theorem ownable2StepDecode_transferOwnership_ok {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (transferOwnershipNewOwnerWord I).toNat < EVM.addressModulus) :
    decodeCalldata (transferOwnershipTransition.params.map Param.name)
      (transitionSignature transferOwnershipTransition).paramTypes I.calldata =
        some (transferOwnershipStore I) := by
  show decodeCalldata ["newOwner"] [addr] I.calldata = some (transferOwnershipStore I)
  simpa [addr, transferOwnershipStore, transferOwnershipNewOwnerValue,
    transferOwnershipNewOwnerWord, calldataWord] using
    decodeCalldata_address_ok (cd := I.calldata) (x := "newOwner") hsz36 hbig hcanon

theorem ownable2StepDecode_transferOwnership_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 36) :
    decodeCalldata (transferOwnershipTransition.params.map Param.name)
      (transitionSignature transferOwnershipTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["newOwner"] [addr] I.calldata = none
  simpa [addr] using
    decodeCalldata_address_none_short (cd := I.calldata) (x := "newOwner") hsz4 hshort

theorem ownable2StepDecode_transferOwnership_none_noncanon {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hnc : ¬ (transferOwnershipNewOwnerWord I).toNat < EVM.addressModulus) :
    decodeCalldata (transferOwnershipTransition.params.map Param.name)
      (transitionSignature transferOwnershipTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["newOwner"] [addr] I.calldata = none
  simpa [addr, transferOwnershipNewOwnerWord, calldataWord] using
    decodeCalldata_address_none_noncanon (cd := I.calldata) (x := "newOwner") hsz36 hbig hnc

theorem ownable2StepDecode_transferOwnership_none_huge {I : ExecutionEnv}
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (transferOwnershipTransition.params.map Param.name)
      (transitionSignature transferOwnershipTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["newOwner"] [addr] I.calldata = none
  simpa [addr] using
    decodeCalldata_address_none_huge (cd := I.calldata) (x := "newOwner") hbig

/-- Static mode: block 283 runs up to the `_pendingOwner` `SSTORE` and halts there. -/
theorem ownable2StepSetPendingStatic283 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256}
    {R : List UInt256}
    (h : RD fork ownable2StepBenchBytecode ee g s0 (UInt256.ofNat 283) (x0 :: R) mem aw rdata σ
      k C)
    (hperm : ee.perm = false) (hov : R.length + 7 ≤ 1024) :
    RDstatic fork ownable2StepBenchBytecode g s0 := by
  have d0 := Examples.OpenZeppelinBench.Ownable2Step.Bytecode.decodes_code (t := 283) rfl
  have r1 := h.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 1) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨_, _, r4⟩ := RD.sload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 1) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (UInt256.ofNat 1) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.push1 (UInt256.ofNat 160) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.shl d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.sub d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup4 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 1) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.push1 (UInt256.ofNat 1) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (UInt256.ofNat 160) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.shl d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.sub d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.not d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.swap1 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.swap2 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.and d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup2 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.or d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.swap1 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.swap2 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  exact RD.sstoreStatic r24 hperm d24.head (by evm_ov)

/-- The address decoder (blocks 164, 530, 546) on calldata that is long enough. -/
theorem ownable2StepTransferOwnershipX_toCheck {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hreach : ∃ k C, RD fork ownable2StepBenchBytecode I g
      (initState σ g A I) ⟨164⟩ [sel] solcFreePtrMem (UInt256.ofNat 3)
      ByteArray.empty σ k C) :
    ∃ k C, RD fork ownable2StepBenchBytecode I g (initState σ g A I) (UInt256.ofNat 546)
      [⟨0⟩, UInt256.ofNat 4, UInt256.ofNat I.calldata.size, UInt256.ofNat 178,
        UInt256.ofNat 97, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ =
      ⟨0⟩ :=
    solcDecodeLenCheckOk_4_32 hsz36 hszhi hsize
  obtain ⟨_, _, rd164⟩ := hreach
  have r530 := ownable2StepBench_block_164 (by rd_stack) rd164
  exact ⟨_, _, ownable2StepBench_block_530_taken (by rd_stack)
    (by
      show UInt256.isZero (UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩)
        ⟨32⟩) ≠ _
      rw [hslt]; decide) r530⟩

theorem ownable2StepTransferOwnershipX_decoded {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (transferOwnershipNewOwnerWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork ownable2StepBenchBytecode I g
      (initState σ g A I) ⟨164⟩ [sel] solcFreePtrMem (UInt256.ofNat 3)
      ByteArray.empty σ k C) :
    ∃ k C, RD fork ownable2StepBenchBytecode I g (initState σ g A I) (UInt256.ofNat 178)
      [transferOwnershipNewOwnerWord I, UInt256.ofNat 97, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, r546⟩ := ownable2StepTransferOwnershipX_toCheck hsz36 hsize hszhi hreach
  have r568 := ownable2StepBench_block_546_taken (by rd_stack)
    (by
      rw [ownable2StepMask_eq]
      show UInt256.eq (transferOwnershipNewOwnerWord I)
        (UInt256.land (transferOwnershipNewOwnerWord I) solcAddrMask) ≠ _
      rw [solcAddrCanon_eq hcanon]; decide) r546
  exact ⟨_, _, ownable2StepBench_block_568 (by rd_stack) (by jump_dest) r568⟩

theorem ownable2StepTransferOwnershipX_decodeRevert_short {σ A I}
    {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 36)
    (hreach : ∃ k C, RD fork ownable2StepBenchBytecode I g
      (initState σ g A I) ⟨164⟩ [sel] solcFreePtrMem (UInt256.ofNat 3)
      ByteArray.empty σ k C) :
    RDrev fork ownable2StepBenchBytecode g (initState σ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ =
      ⟨1⟩ :=
    solcDecodeLenCheckShort_4_32 hsz4 hshort hsize
  obtain ⟨_, _, rd164⟩ := hreach
  have r530 := ownable2StepBench_block_164 (by rd_stack) rd164
  have r543 := ownable2StepBench_block_530_fallthrough (by rd_stack)
    (by
      show UInt256.isZero (UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩)
        ⟨32⟩) = _
      rw [hslt]; decide) r530
  exact ownable2StepBench_block_543 (by rd_stack) r543

theorem ownable2StepTransferOwnershipX_decodeRevert_huge {σ A I}
    {g : Sat256} {sel : UInt256}
    (hsize : I.calldata.size < UInt256.size) (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork ownable2StepBenchBytecode I g
      (initState σ g A I) ⟨164⟩ [sel] solcFreePtrMem (UInt256.ofNat 3)
      ByteArray.empty σ k C) :
    RDrev fork ownable2StepBenchBytecode g (initState σ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ =
      ⟨1⟩ :=
    solcDecodeLenCheckHuge_4_32 hbig hsize
  obtain ⟨_, _, rd164⟩ := hreach
  have r530 := ownable2StepBench_block_164 (by rd_stack) rd164
  have r543 := ownable2StepBench_block_530_fallthrough (by rd_stack)
    (by
      show UInt256.isZero (UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩)
        ⟨32⟩) = _
      rw [hslt]; decide) r530
  exact ownable2StepBench_block_543 (by rd_stack) r543

theorem ownable2StepTransferOwnershipX_decodeRevert_noncanon {σ A I}
    {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hnc : UInt256.eq (transferOwnershipNewOwnerWord I)
        (UInt256.land (transferOwnershipNewOwnerWord I) solcAddrMask) = ⟨0⟩)
    (hreach : ∃ k C, RD fork ownable2StepBenchBytecode I g
      (initState σ g A I) ⟨164⟩ [sel] solcFreePtrMem (UInt256.ofNat 3)
      ByteArray.empty σ k C) :
    RDrev fork ownable2StepBenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r546⟩ := ownable2StepTransferOwnershipX_toCheck hsz36 hsize hszhi hreach
  have r565 := ownable2StepBench_block_546_fallthrough (by rd_stack)
    (by
      rw [ownable2StepMask_eq]
      show UInt256.eq (transferOwnershipNewOwnerWord I)
        (UInt256.land (transferOwnershipNewOwnerWord I) solcAddrMask) = _
      rw [hnc]; rfl) r546
  exact ownable2StepBench_block_565 (by rd_stack) r565

/-- The `transferOwnership` success path: with write permission the run returns; in static mode
    it halts at the `_pendingOwner` `SSTORE`. -/
theorem ownable2StepX_transferOwnership_success {σ A I} {g : Sat256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (transferOwnershipNewOwnerWord I).toNat < EVM.addressModulus)
    (howner :
      UInt256.land (transferOwnershipOwnerWord σ I) solcAddrMask = ownable2StepSourceWord I)
    (hreach : ∃ k C, RD fork ownable2StepBenchBytecode I g
      (initState σ g A I) ⟨164⟩ [ownable2StepSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    (I.perm = true ∧ RDret fork ownable2StepBenchBytecode g (initState σ g A I)
      (transferOwnershipAfterPendingMap σ I) ByteArray.empty)
    ∨ (I.perm = false ∧ RDstatic fork ownable2StepBenchBytecode g (initState σ g A I)) := by
  obtain ⟨_, _, rd178⟩ := ownable2StepTransferOwnershipX_decoded
    (σ := σ) (A := A) (g := g)
    (sel := ownable2StepSelWord I) hsz36 hsize hszhi hcanon hreach
  have rd275 := ownable2StepBench_block_178 (by rd_stack) rd178
  have rd387 := ownable2StepBench_block_275 (by rd_stack) rd275
  obtain ⟨_, _, rd283⟩ := ownable2StepOnlyOwnerPass rd387 howner (by jump_dest) (by rd_stack)
  by_cases hp : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hp
    exact Or.inr ⟨hpf, ownable2StepSetPendingStatic283 rd283 hpf (by rd_stack)⟩
  refine Or.inl ⟨hp, ?_⟩
  obtain ⟨_, _, rd331⟩ := ownable2StepBench_block_283 (by rd_stack) hp rd283
  have rd97 := ownable2StepBench_block_331 (by rd_stack) hp (by jump_dest) rd331
  have r := ownable2StepBench_block_97 (by rd_stack) rd97
  rw [ownable2StepMask_eq] at r
  have hmap : transferOwnershipAfterPendingMap σ I = sstoreAccountMap I.codeOwner σ
      (UInt256.ofNat 1) (UInt256.lor (UInt256.land (transferOwnershipNewOwnerWord I) solcAddrMask)
        (UInt256.land (transferOwnershipPendingOwnerWord σ I) (UInt256.lnot solcAddrMask))) := by
    unfold transferOwnershipAfterPendingMap transferOwnershipSetPendingWord
      ownable2StepSetAddressWord
    rw [u256_lor_comm]; rfl
  rw [hmap]
  exact r

theorem ownable2StepX_transferOwnership_revert_owner {σ A I} {g : Sat256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (transferOwnershipNewOwnerWord I).toNat < EVM.addressModulus)
    (howner :
      UInt256.land (transferOwnershipOwnerWord σ I) solcAddrMask ≠ ownable2StepSourceWord I)
    (hreach : ∃ k C, RD fork ownable2StepBenchBytecode I g
      (initState σ g A I) ⟨164⟩ [ownable2StepSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork ownable2StepBenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, rd178⟩ := ownable2StepTransferOwnershipX_decoded
    (σ := σ) (A := A) (g := g)
    (sel := ownable2StepSelWord I) hsz36 hsize hszhi hcanon hreach
  have rd275 := ownable2StepBench_block_178 (by rd_stack) rd178
  have rd387 := ownable2StepBench_block_275 (by rd_stack) rd275
  exact ownable2StepOnlyOwnerRevert rd387 howner (by rd_stack)

theorem ownable2StepTransferOwnershipBody {σ A I}
    {g : UInt256}
    (hcode : I.code = ownable2StepBenchBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0xf2, 0xfd, 0xe3, 0x8b]⟩)
    (hreach : ∃ k C, RD fork ownable2StepBenchBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨164⟩
      [ownable2StepSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C) :
    runtimeRefinementFor fork config contract σ g A I := by
  have _hsize : I.calldata.size < UInt256.size := hsize
  have hsz4 := ownable2StepTransferOwnershipSelector_size hsel
  have hd := ownable2StepDispatch_transferOwnership (cd := I.calldata) hsel
  by_cases hsz36 : 36 ≤ I.calldata.size
  · by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · by_cases hcanon : (transferOwnershipNewOwnerWord I).toNat < EVM.addressModulus
      · let evmS := initState σ (Sat256.ofUInt256 g) A I
        by_cases howner :
            UInt256.land (transferOwnershipOwnerWord σ I) solcAddrMask =
              ownable2StepSourceWord I
        · have hownerStele :
              UInt256.land (Stele.EVM.storageLoad evmS evmS.executionEnv.codeOwner ⟨0⟩)
                  solcAddrMask =
                ownable2StepSourceWord evmS.executionEnv := by
            simpa [evmS, initState, Stele.EVM.storageLoad, State.lookupAccount,
              transferOwnershipOwnerWord, ownable2StepSourceWord] using! howner
          have hdec := ownable2StepDecode_transferOwnership_ok (I := I) hsz36 hbig hcanon
          by_cases hperm : I.perm = true
          · have hbody := ownable2StepTransferOwnershipBodyReturns (fork := fork) (hperm := hperm) evmS I
              (by simp only [evmS, initState]; exact hwv) hownerStele hcanon
            exact (permSplit_true hperm (ownable2StepX_transferOwnership_success
                (g := Sat256.ofUInt256 g) hsz36 hsize hbig hcanon howner hreach))
              |>.reEquivExecutionGen hcode hd hdec hbody
                (by
                  rw [transferOwnershipAfterPendingState_accountMap]
                  simp [evmS, initState, transferOwnershipAfterPendingMap,
                    transferOwnershipSetPendingWord, transferOwnershipPendingOwnerWord,
                    Stele.EVM.storageLoad, State.lookupAccount, Account.lookupStorage])
                (returnEquiv.fallthrough rfl rfl (by
                  simp [transferOwnershipTransition, encodeReturnValues?, encodeABIValues?, encodeABIValuesFrom?,
                    abiTupleHeadSize?]; rfl))
          · have hpf : I.perm = false := by simpa using hperm
            have hbody := ownable2StepTransferOwnershipBodyStatic (fork := fork) evmS I
              (by simp only [evmS, initState]; exact hwv) hownerStele hcanon
              (by simp only [evmS, initState]; exact hpf)
            exact (permSplit_false hpf (ownable2StepX_transferOwnership_success
                (g := Sat256.ofUInt256 g) hsz36 hsize hbig hcanon howner hreach))
              |>.reEquivStaticHalt hcode hd hdec hbody
        · have hownerStele :
              UInt256.land (Stele.EVM.storageLoad evmS evmS.executionEnv.codeOwner ⟨0⟩)
                  solcAddrMask ≠
                ownable2StepSourceWord evmS.executionEnv := by
            intro h
            apply howner
            simpa [evmS, initState, Stele.EVM.storageLoad, State.lookupAccount,
              transferOwnershipOwnerWord, ownable2StepSourceWord] using! h
          have hdec := ownable2StepDecode_transferOwnership_ok (I := I) hsz36 hbig hcanon
          have hbody := ownable2StepTransferOwnershipBodyReverts_owner (fork := fork) evmS I
            (by simp only [evmS, initState]; exact hwv) hownerStele
          exact (ownable2StepX_transferOwnership_revert_owner (g := Sat256.ofUInt256 g)
              hsz36 hsize hbig hcanon howner hreach)
            |>.reEquivExecutionRevert hcode hd hdec hbody
      · have hnc :
            UInt256.eq (transferOwnershipNewOwnerWord I)
              (UInt256.land (transferOwnershipNewOwnerWord I) solcAddrMask) = ⟨0⟩ :=
          uInt256_eq_zero_of_ne (fun he => hcanon (solcAddrCanonical_of_clean he))
        exact (ownable2StepTransferOwnershipX_decodeRevert_noncanon (g := Sat256.ofUInt256 g)
            hsz36 hsize hbig hnc hreach)
          |>.reEquivDecodingFailed hcode hd
            (ownable2StepDecode_transferOwnership_none_noncanon (I := I) hsz36 hbig hcanon)
    · have hbigLe : 2 ^ 255 + 4 ≤ I.calldata.size := by omega
      exact (ownable2StepTransferOwnershipX_decodeRevert_huge (g := Sat256.ofUInt256 g)
          hsize hbigLe hreach)
        |>.reEquivDecodingFailed hcode hd
          (ownable2StepDecode_transferOwnership_none_huge (I := I) hbigLe)
  · have hshort : I.calldata.size < 36 := by omega
    exact (ownable2StepTransferOwnershipX_decodeRevert_short (g := Sat256.ofUInt256 g)
        hsz4 hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hd
        (ownable2StepDecode_transferOwnership_none_short (I := I) hsz4 hshort)

end OpenZeppelinBench.Ownable2Step
