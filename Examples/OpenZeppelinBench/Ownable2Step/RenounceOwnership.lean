import Reasoning.EVMWord
import Examples.OpenZeppelinBench.Ownable2Step.Storage
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace OpenZeppelinBench.Ownable2Step

open ownable2StepBenchBlocks

/-! ## `renounceOwnership()` -/

def renounceOwnershipOwnerWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨0⟩ ⟨0⟩)

def renounceOwnershipPendingOwnerWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨1⟩ ⟨0⟩)

abbrev renounceOwnershipOwnerAddressWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (renounceOwnershipOwnerWord σ I) solcAddrMask

def renounceOwnershipClearAddressWord (old : UInt256) : UInt256 :=
  ownable2StepSetAddressWord old ⟨0⟩

def renounceOwnershipAfterPendingMap (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner σ ⟨1⟩
    (renounceOwnershipClearAddressWord (renounceOwnershipPendingOwnerWord σ I))

def renounceOwnershipOwnerWordAfterPending (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  renounceOwnershipAfterPendingMap σ I |>.get? I.codeOwner |>.option ⟨0⟩
    (fun acc => acc.storage.getD ⟨0⟩ ⟨0⟩)

def renounceOwnershipSetOwnerWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  renounceOwnershipClearAddressWord (renounceOwnershipOwnerWordAfterPending σ I)

def renounceOwnershipAfterOwnerMap (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner (renounceOwnershipAfterPendingMap σ I) ⟨0⟩
    (renounceOwnershipSetOwnerWord σ I)

def renounceOwnershipAfterPendingState (evm : EVM.State) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨1⟩
    (renounceOwnershipClearAddressWord
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩))

def renounceOwnershipAfterOwnerState (evm : EVM.State) : EVM.State :=
  Stele.EVM.storageStore (renounceOwnershipAfterPendingState evm)
    (renounceOwnershipAfterPendingState evm).executionEnv.codeOwner ⟨0⟩
    (renounceOwnershipClearAddressWord
      (Stele.EVM.storageLoad (renounceOwnershipAfterPendingState evm)
        (renounceOwnershipAfterPendingState evm).executionEnv.codeOwner ⟨0⟩))

theorem renounceOwnershipAfterPendingState_accountMap (evm : EVM.State) :
    (renounceOwnershipAfterPendingState evm).accountMap =
      sstoreAccountMap evm.executionEnv.codeOwner evm.accountMap ⟨1⟩
        (renounceOwnershipClearAddressWord
          (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩)) := by
  simp [renounceOwnershipAfterPendingState, storageStore_accountMap]

theorem renounceOwnershipAfterPendingState_executionEnv (evm : EVM.State) :
    (renounceOwnershipAfterPendingState evm).executionEnv = evm.executionEnv := by
  simp [renounceOwnershipAfterPendingState, storageStore_executionEnv]

theorem renounceOwnershipAfterOwnerState_accountMap (evm : EVM.State) :
    (renounceOwnershipAfterOwnerState evm).accountMap =
      sstoreAccountMap (renounceOwnershipAfterPendingState evm).executionEnv.codeOwner
        (renounceOwnershipAfterPendingState evm).accountMap ⟨0⟩
        (renounceOwnershipClearAddressWord
          (Stele.EVM.storageLoad (renounceOwnershipAfterPendingState evm)
            (renounceOwnershipAfterPendingState evm).executionEnv.codeOwner ⟨0⟩)) := by
  simp [renounceOwnershipAfterOwnerState, storageStore_accountMap]

theorem renounceOwnershipAfterOwnerState_executionEnv (evm : EVM.State) :
    (renounceOwnershipAfterOwnerState evm).executionEnv =
      (renounceOwnershipAfterPendingState evm).executionEnv := by
  simp [renounceOwnershipAfterOwnerState, storageStore_executionEnv]

theorem evalExpr_renounceOwnership_owner (evm : EVM.State) :
    evalExpr? config { contract := contract, locals := ∅ } evm (.storage ownerRef) =
      .ok (.address (AccountAddress.ofNat
        (UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩)
          solcAddrMask).toNat)) := by
  have her : evalStorageRef config { contract := contract, locals := ∅ } evm
      ownerRef = .ok { base := "_owner", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, ownerRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? contract.storage
      ({ base := "_owner", steps := [] } : EvaledStorageRef) = some (.elem .address) := by
    decide
  erw [evalExpr_storage_scalar (hbackend := rfl) (t := .address) (hbase := by simp) (her := her)
    (hty := hty) (hloc := by rfl), storageLocLoad_address_offset0]

theorem evalExpr_renounceOwnership_sender (evm : EVM.State) :
    evalExpr? config { contract := contract, locals := ∅ } evm sender =
      .ok (.address evm.executionEnv.source) := by
  simp [sender, evalExpr?, envValue, pure]

theorem evalExpr_renounceOwnership_owner_eq_true (evm : EVM.State)
    (howner :
      UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩) solcAddrMask =
        ownable2StepSourceWord evm.executionEnv) :
    evalExpr? config { contract := contract, locals := ∅ } evm
      (.binary .eq (.storage ownerRef) sender) = .ok (.bool true) := by
  simp only [evalExpr?, evalExpr_renounceOwnership_owner, evalExpr_renounceOwnership_sender,
    bind, EvalResult.bind, evalBinaryOp?]
  rw [ownable2StepMaskedAddress_eq_source_of_word_eq (I := evm.executionEnv) howner]
  simp [BEq.beq]

theorem evalExpr_renounceOwnership_owner_eq_false (evm : EVM.State)
    (howner :
      UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩) solcAddrMask ≠
        ownable2StepSourceWord evm.executionEnv) :
    evalExpr? config { contract := contract, locals := ∅ } evm
      (.binary .eq (.storage ownerRef) sender) = .ok (.bool false) := by
  simp only [evalExpr?, evalExpr_renounceOwnership_owner, evalExpr_renounceOwnership_sender,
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

theorem evalExpr_renounceOwnership_zeroAddr (evm : EVM.State) :
    evalExpr? config { contract := contract, locals := ∅ } evm zeroAddr =
      .ok (.address (AccountAddress.ofNat 0)) := by
  simp [zeroAddr, addrSt, evalExpr?, castValue?, EvalResult.bind, EvalResult.ofOption, pure, bind]

theorem evalExpr_renounceOwnership_zeroAddr_afterPending (evm : EVM.State) :
    evalExpr? config { contract := contract, locals := ∅ }
      (renounceOwnershipAfterPendingState evm) zeroAddr =
        .ok (.address (AccountAddress.ofNat 0)) := by
  simp [zeroAddr, addrSt, evalExpr?, castValue?, EvalResult.bind, EvalResult.ofOption, pure, bind]

theorem renounceOwnershipAssignPending (evm : EVM.State) :
    assignStorageRef? config { contract := contract, locals := ∅ } evm .storage pendingOwnerRef
        (.address (AccountAddress.ofNat 0)) =
      .ok ({ contract := contract, locals := ∅ }, renounceOwnershipAfterPendingState evm) := by
  have her : evalStorageRef config { contract := contract, locals := ∅ } evm
      pendingOwnerRef = .ok { base := "_pendingOwner", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, pendingOwnerRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? contract.storage
      ({ base := "_pendingOwner", steps := [] } : EvaledStorageRef) =
      some (.elem .address) := by
    decide
  have hstore :
      storageLocStore evm (addrLoc ⟨1⟩) (.address (AccountAddress.ofNat 0)) =
        some (renounceOwnershipAfterPendingState evm) := by
    simpa [renounceOwnershipAfterPendingState, renounceOwnershipClearAddressWord] using!
      storageLocStore_address_offset0 evm ⟨1⟩ ⟨0⟩ (by decide)
  exact assignStorageRef_storage_scalar_value (hbackend := rfl) (cfg := config)
    (stele := { contract := contract, locals := ∅ }) (evm := evm)
    (evm' := renounceOwnershipAfterPendingState evm) (slot := pendingOwnerRef)
    (er := { base := "_pendingOwner", steps := [] }) (ty := .elem .address)
    (loc := addrLoc ⟨1⟩) (value := .address (AccountAddress.ofNat 0))
    (hbase := by simp) (her := her) (hty := hty) (hloc := by rfl)
    (hleaf := Or.inl ⟨_, rfl⟩) (hstore := hstore)

theorem renounceOwnershipAssignOwner (evm : EVM.State) :
    assignStorageRef? config { contract := contract, locals := ∅ }
        (renounceOwnershipAfterPendingState evm) .storage ownerRef
        (.address (AccountAddress.ofNat 0)) =
      .ok ({ contract := contract, locals := ∅ }, renounceOwnershipAfterOwnerState evm) := by
  have her : evalStorageRef config { contract := contract, locals := ∅ }
      (renounceOwnershipAfterPendingState evm) ownerRef =
        .ok { base := "_owner", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, ownerRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? contract.storage
      ({ base := "_owner", steps := [] } : EvaledStorageRef) = some (.elem .address) := by
    decide
  have hstore :
      storageLocStore (renounceOwnershipAfterPendingState evm) (addrLoc ⟨0⟩)
          (.address (AccountAddress.ofNat 0)) =
        some (renounceOwnershipAfterOwnerState evm) := by
    simpa [renounceOwnershipAfterOwnerState, renounceOwnershipClearAddressWord] using!
      storageLocStore_address_offset0 (renounceOwnershipAfterPendingState evm) ⟨0⟩
        ⟨0⟩ (by decide)
  exact assignStorageRef_storage_scalar_value (hbackend := rfl) (cfg := config)
    (stele := { contract := contract, locals := ∅ })
    (evm := renounceOwnershipAfterPendingState evm)
    (evm' := renounceOwnershipAfterOwnerState evm) (slot := ownerRef)
    (er := { base := "_owner", steps := [] }) (ty := .elem .address)
    (loc := addrLoc ⟨0⟩) (value := .address (AccountAddress.ofNat 0))
    (hbase := by simp) (her := her) (hty := hty) (hloc := by rfl)
    (hleaf := Or.inl ⟨_, rfl⟩) (hstore := hstore)

theorem ownable2StepRenounceOwnershipBodyReturns (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (howner :
      UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩) solcAddrMask =
        ownable2StepSourceWord evm.executionEnv)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork config contract evm ∅ renounceOwnershipTransition.body
      (.returned { contract := contract, locals := ∅ } (renounceOwnershipAfterOwnerState evm)
        none) := by
  refine ExecFuncBody.execBlockOK ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_renounceOwnership_owner_eq_true evm howner)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr hperm)
      (evalExpr_renounceOwnership_zeroAddr evm)
      (renounceOwnershipAssignPending evm)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa [renounceOwnershipAfterPendingState] using hperm))
      (evalExpr_renounceOwnership_zeroAddr_afterPending evm)
      (renounceOwnershipAssignOwner evm)) ?_
  exact ExecBlock.nil

/-- Static mode: the body halts at its first write (clearing `_pendingOwner`). -/
theorem ownable2StepRenounceOwnershipBodyStatic (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (howner :
      UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩) solcAddrMask =
        ownable2StepSourceWord evm.executionEnv)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork config contract evm ∅ renounceOwnershipTransition.body
      .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_renounceOwnership_owner_eq_true evm howner)) ?_
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (evalExpr_renounceOwnership_zeroAddr evm)
      (renounceOwnershipAssignPending evm) hperm)

theorem ownable2StepRenounceOwnershipBodyReverts_owner (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (howner :
      UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩) solcAddrMask ≠
        ownable2StepSourceWord evm.executionEnv) :
    ExecTransitionBody fork config contract evm ∅ renounceOwnershipTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (evalExpr_renounceOwnership_owner_eq_false evm howner))

theorem ownable2StepRenounceOwnershipSelector_size {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x71, 0x50, 0x18, 0xa6]⟩) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x71, 0x50, 0x18, 0xa6]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem ownable2StepDispatch_renounceOwnership {cd : ByteArray}
    (hsel : ((⟨#[0x71, 0x50, 0x18, 0xa6]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg contract cd = some renounceOwnershipTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0x71, 0x50, 0x18, 0xa6]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [acceptOwnershipTransition, ownerTransition, pendingOwnerTransition])
    (post := [transferOwnershipTransition]) rfl rfl ?_
    (by rw [selectorOf, renounceOwnershipSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · rw [selectorOf, acceptOwnershipSelectorBytes, hcd]; decide
  · rw [selectorOf, ownerSelectorBytes, hcd]; decide
  · rw [selectorOf, pendingOwnerSelectorBytes, hcd]; decide

theorem ownable2StepDecode_renounceOwnership {I : ExecutionEnv}
    (hsz : 4 ≤ I.calldata.size) :
    decodeCalldata (renounceOwnershipTransition.params.map Param.name)
      (transitionSignature renounceOwnershipTransition).paramTypes I.calldata = some ∅ := by
  show decodeCalldata [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

/-- The `renounceOwnership` success path: with write permission the run returns; in static mode
    it halts at the first `SSTORE` of `_transferOwnership`. -/
theorem ownable2StepX_renounceOwnership_success {σ A I} {g : Sat256}
    (howner :
      UInt256.land (renounceOwnershipOwnerWord σ I) solcAddrMask =
        ownable2StepSourceWord I)
    (hreach : ∃ k C, RD fork ownable2StepBenchBytecode I g
      (initState σ g A I) ⟨89⟩ [ownable2StepSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    (I.perm = true ∧ RDret fork ownable2StepBenchBytecode g (initState σ g A I)
      (renounceOwnershipAfterOwnerMap σ I) ByteArray.empty)
    ∨ (I.perm = false ∧ RDstatic fork ownable2StepBenchBytecode g (initState σ g A I)) := by
  obtain ⟨_, _, rd89⟩ := hreach
  have rd183 := ownable2StepBench_block_89 (by rd_stack) rd89
  have rd387 := ownable2StepBench_block_183 (by rd_stack) rd183
  obtain ⟨_, _, rd191⟩ := ownable2StepOnlyOwnerPass rd387 howner (by jump_dest) (by rd_stack)
  have rd431 := ownable2StepBench_block_191 (by rd_stack) rd191
  by_cases hp : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hp
    exact Or.inr ⟨hpf, ownable2StepTransferStatic431 rd431 hpf (by rd_stack)⟩
  refine Or.inl ⟨hp, ?_⟩
  obtain ⟨_, _, rd272⟩ := ownable2StepBench_block_431 (by rd_stack) hp rd431
  have rd200 := ownable2StepBench_block_272 (by rd_stack) (by jump_dest) rd272
  have rd97 := ownable2StepBench_block_200 (by rd_stack) (by jump_dest) rd200
  have r := ownable2StepBench_block_97 (by rd_stack) rd97
  rw [ownable2StepMask_eq, ownable2StepClearMask_eq, ownable2StepSetMask_eq] at r
  exact r

theorem ownable2StepX_renounceOwnership_revert_owner {σ A I} {g : Sat256}
    (howner :
      UInt256.land (renounceOwnershipOwnerWord σ I) solcAddrMask ≠
        ownable2StepSourceWord I)
    (hreach : ∃ k C, RD fork ownable2StepBenchBytecode I g
      (initState σ g A I) ⟨89⟩ [ownable2StepSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork ownable2StepBenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, rd89⟩ := hreach
  have rd183 := ownable2StepBench_block_89 (by rd_stack) rd89
  have rd387 := ownable2StepBench_block_183 (by rd_stack) rd183
  exact ownable2StepOnlyOwnerRevert rd387 howner (by rd_stack)

theorem ownable2StepRenounceOwnershipBody {σ A I}
    {g : UInt256}
    (hcode : I.code = ownable2StepBenchBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x71, 0x50, 0x18, 0xa6]⟩)
    (hreach : ∃ k C, RD fork ownable2StepBenchBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨89⟩
      [ownable2StepSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C) :
    runtimeRefinementFor fork config contract σ g A I := by
  have _hsize : I.calldata.size < UInt256.size := hsize
  have hsz := ownable2StepRenounceOwnershipSelector_size hsel
  have hd := ownable2StepDispatch_renounceOwnership (cd := I.calldata) hsel
  have hdec := ownable2StepDecode_renounceOwnership (I := I) hsz
  let evmS := initState σ (Sat256.ofUInt256 g) A I
  by_cases howner :
      UInt256.land (renounceOwnershipOwnerWord σ I) solcAddrMask =
        ownable2StepSourceWord I
  · have hownerStele :
        UInt256.land (Stele.EVM.storageLoad evmS evmS.executionEnv.codeOwner ⟨0⟩)
            solcAddrMask =
          ownable2StepSourceWord evmS.executionEnv := by
      simpa [evmS, initState, Stele.EVM.storageLoad, State.lookupAccount,
        renounceOwnershipOwnerWord, ownable2StepSourceWord] using! howner
    by_cases hperm : I.perm = true
    · have hbody := ownable2StepRenounceOwnershipBodyReturns (fork := fork) (hperm := hperm) evmS
        (by simp only [evmS, initState]; exact hwv) hownerStele
      exact (permSplit_true hperm (ownable2StepX_renounceOwnership_success
          (g := Sat256.ofUInt256 g) howner hreach))
        |>.reEquivExecutionGen hcode hd hdec hbody
          (by
            rw [renounceOwnershipAfterOwnerState_accountMap,
              renounceOwnershipAfterPendingState_accountMap]
            simp [evmS, initState, renounceOwnershipAfterOwnerMap,
              renounceOwnershipAfterPendingMap, renounceOwnershipPendingOwnerWord,
              renounceOwnershipOwnerWordAfterPending, renounceOwnershipSetOwnerWord,
              renounceOwnershipAfterPendingState_accountMap,
              renounceOwnershipAfterPendingState_executionEnv, Stele.EVM.storageLoad,
              State.lookupAccount, Account.lookupStorage])
          (returnEquiv.fallthrough rfl rfl (by
            simp [renounceOwnershipTransition, encodeReturnValues?, encodeABIValues?, encodeABIValuesFrom?,
              abiTupleHeadSize?]; rfl))
    · have hpf : I.perm = false := by simpa using hperm
      have hbody := ownable2StepRenounceOwnershipBodyStatic (fork := fork) evmS
        (by simp only [evmS, initState]; exact hwv) hownerStele
        (by simp only [evmS, initState]; exact hpf)
      exact (permSplit_false hpf (ownable2StepX_renounceOwnership_success
          (g := Sat256.ofUInt256 g) howner hreach))
        |>.reEquivStaticHalt hcode hd hdec hbody
  · have hownerStele :
        UInt256.land (Stele.EVM.storageLoad evmS evmS.executionEnv.codeOwner ⟨0⟩)
            solcAddrMask ≠
          ownable2StepSourceWord evmS.executionEnv := by
      intro h
      apply howner
      simpa [evmS, initState, Stele.EVM.storageLoad, State.lookupAccount,
        renounceOwnershipOwnerWord, ownable2StepSourceWord] using! h
    have hbody := ownable2StepRenounceOwnershipBodyReverts_owner (fork := fork) evmS
      (by simp only [evmS, initState]; exact hwv) hownerStele
    exact (ownable2StepX_renounceOwnership_revert_owner (g := Sat256.ofUInt256 g)
        howner hreach)
      |>.reEquivExecutionRevert hcode hd hdec hbody

end OpenZeppelinBench.Ownable2Step
