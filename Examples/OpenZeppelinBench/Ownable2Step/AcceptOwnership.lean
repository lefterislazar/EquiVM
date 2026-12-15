import Examples.OpenZeppelinBench.Ownable2Step.Storage
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace OpenZeppelinBench.Ownable2Step

open ownable2StepBenchBlocks

/-! ## `acceptOwnership()` -/

def acceptOwnershipSourceWord (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat I.source.val

def acceptOwnershipPendingOwnerWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨1⟩ ⟨0⟩)

def acceptOwnershipOwnerWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨0⟩ ⟨0⟩)

abbrev acceptOwnershipPendingOwnerAddressWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (acceptOwnershipPendingOwnerWord σ I) solcAddrMask

def acceptOwnershipClearPendingWord (old : UInt256) : UInt256 :=
  ownable2StepSetAddressWord old ⟨0⟩

def acceptOwnershipAfterPendingMap (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner σ ⟨1⟩
    (acceptOwnershipClearPendingWord (acceptOwnershipPendingOwnerWord σ I))

def acceptOwnershipOwnerWordAfterPending (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  acceptOwnershipAfterPendingMap σ I |>.get? I.codeOwner |>.option ⟨0⟩
    (fun acc => acc.storage.getD ⟨0⟩ ⟨0⟩)

def acceptOwnershipSetOwnerWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  ownable2StepSetAddressWord (acceptOwnershipOwnerWordAfterPending σ I)
    (acceptOwnershipSourceWord I)

def acceptOwnershipAfterOwnerMap (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner (acceptOwnershipAfterPendingMap σ I) ⟨0⟩
    (acceptOwnershipSetOwnerWord σ I)

def acceptOwnershipAfterPendingState (evm : EVM.State) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨1⟩
    (acceptOwnershipClearPendingWord
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩))

def acceptOwnershipAfterOwnerState (evm : EVM.State) : EVM.State :=
  Stele.EVM.storageStore (acceptOwnershipAfterPendingState evm)
    (acceptOwnershipAfterPendingState evm).executionEnv.codeOwner ⟨0⟩
    (ownable2StepSetAddressWord
      (Stele.EVM.storageLoad (acceptOwnershipAfterPendingState evm)
        (acceptOwnershipAfterPendingState evm).executionEnv.codeOwner ⟨0⟩)
      (UInt256.ofNat (acceptOwnershipAfterPendingState evm).executionEnv.source.val))

theorem acceptOwnershipSourceWord_toNat (I : ExecutionEnv) :
    (acceptOwnershipSourceWord I).toNat = I.source.val := by
  unfold acceptOwnershipSourceWord
  exact ulit_toNat' _ (lt_of_lt_of_le I.source.isLt
    (show AccountAddress.size ≤ UInt256.size from by decide))

theorem acceptOwnershipSourceWord_canonical (I : ExecutionEnv) :
    (acceptOwnershipSourceWord I).toNat < EVM.addressModulus := by
  rw [acceptOwnershipSourceWord_toNat]
  exact I.source.isLt

theorem acceptOwnershipSource_ofNat (I : ExecutionEnv) :
    AccountAddress.ofNat (acceptOwnershipSourceWord I).toNat = I.source := by
  apply Fin.ext
  unfold AccountAddress.ofNat
  rw [acceptOwnershipSourceWord_toNat, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt I.source.isLt

theorem acceptOwnershipMaskedAddress_eq_source_of_word_eq {w : UInt256} {I : ExecutionEnv}
    (h : UInt256.land w solcAddrMask = acceptOwnershipSourceWord I) :
    AccountAddress.ofNat (UInt256.land w solcAddrMask).toNat = I.source := by
  rw [h, acceptOwnershipSource_ofNat]

theorem acceptOwnershipWord_eq_of_maskedAddress_eq_source {w : UInt256} {I : ExecutionEnv}
    (h : AccountAddress.ofNat (UInt256.land w solcAddrMask).toNat = I.source) :
    UInt256.land w solcAddrMask = acceptOwnershipSourceWord I := by
  apply u256_inj
  have hcanon := solcAddrMask_result_canonical w
  have hval := congrArg Fin.val h
  unfold AccountAddress.ofNat at hval
  rw [Fin.val_ofNat] at hval
  rw [acceptOwnershipSourceWord_toNat]
  rw [Nat.mod_eq_of_lt (by
    simpa [EVM.addressModulus, EVM.twoPow, AccountAddress.size] using hcanon)] at hval
  exact hval

theorem acceptOwnershipAfterPendingState_accountMap (evm : EVM.State) :
    (acceptOwnershipAfterPendingState evm).accountMap =
      sstoreAccountMap evm.executionEnv.codeOwner evm.accountMap ⟨1⟩
        (acceptOwnershipClearPendingWord
          (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩)) := by
  simp [acceptOwnershipAfterPendingState, storageStore_accountMap]

theorem acceptOwnershipAfterPendingState_executionEnv (evm : EVM.State) :
    (acceptOwnershipAfterPendingState evm).executionEnv = evm.executionEnv := by
  simp [acceptOwnershipAfterPendingState, storageStore_executionEnv]

theorem acceptOwnershipAfterOwnerState_accountMap (evm : EVM.State) :
    (acceptOwnershipAfterOwnerState evm).accountMap =
      sstoreAccountMap (acceptOwnershipAfterPendingState evm).executionEnv.codeOwner
        (acceptOwnershipAfterPendingState evm).accountMap ⟨0⟩
        (ownable2StepSetAddressWord
          (Stele.EVM.storageLoad (acceptOwnershipAfterPendingState evm)
            (acceptOwnershipAfterPendingState evm).executionEnv.codeOwner ⟨0⟩)
          (UInt256.ofNat (acceptOwnershipAfterPendingState evm).executionEnv.source.val)) := by
  simp [acceptOwnershipAfterOwnerState, storageStore_accountMap]

theorem acceptOwnershipAfterOwnerState_executionEnv (evm : EVM.State) :
    (acceptOwnershipAfterOwnerState evm).executionEnv =
      (acceptOwnershipAfterPendingState evm).executionEnv := by
  simp [acceptOwnershipAfterOwnerState, storageStore_executionEnv]

theorem evalExpr_acceptOwnership_pendingOwner (evm : EVM.State) :
    evalExpr? config { contract := contract, locals := ∅ } evm (.storage pendingOwnerRef) =
      .ok (.address (AccountAddress.ofNat
        (UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩)
          solcAddrMask).toNat)) := by
  have her : evalStorageRef config { contract := contract, locals := ∅ } evm
      pendingOwnerRef = .ok { base := "_pendingOwner", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, pendingOwnerRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? contract.storage
      ({ base := "_pendingOwner", steps := [] } : EvaledStorageRef) =
      some (.elem .address) := by
    decide
  erw [evalExpr_storage_scalar (hbackend := rfl) (t := .address) (hbase := by simp) (her := her)
    (hty := hty) (hloc := by rfl), storageLocLoad_address_offset0]

theorem evalExpr_acceptOwnership_sender (evm : EVM.State) :
    evalExpr? config { contract := contract, locals := ∅ } evm sender =
      .ok (.address evm.executionEnv.source) := by
  simp [sender, evalExpr?, envValue, pure]

theorem evalExpr_acceptOwnership_pendingOwner_eq_true (evm : EVM.State)
    (h :
      UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩) solcAddrMask =
        UInt256.ofNat evm.executionEnv.source.val) :
    evalExpr? config { contract := contract, locals := ∅ } evm
      (.binary .eq (.storage pendingOwnerRef) sender) = .ok (.bool true) := by
  simp only [evalExpr?, evalExpr_acceptOwnership_pendingOwner, evalExpr_acceptOwnership_sender,
    bind, EvalResult.bind, evalBinaryOp?]
  rw [acceptOwnershipMaskedAddress_eq_source_of_word_eq (I := evm.executionEnv) h]
  simp [BEq.beq]

theorem evalExpr_acceptOwnership_pendingOwner_eq_false (evm : EVM.State)
    (h :
      UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩) solcAddrMask ≠
        UInt256.ofNat evm.executionEnv.source.val) :
    evalExpr? config { contract := contract, locals := ∅ } evm
      (.binary .eq (.storage pendingOwnerRef) sender) = .ok (.bool false) := by
  simp only [evalExpr?, evalExpr_acceptOwnership_pendingOwner, evalExpr_acceptOwnership_sender,
    bind, EvalResult.bind, evalBinaryOp?]
  have haddr :
      AccountAddress.ofNat
          (UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩)
            solcAddrMask).toNat ≠ evm.executionEnv.source := by
    intro haddr
    exact h (acceptOwnershipWord_eq_of_maskedAddress_eq_source haddr)
  rw [show ((.address (AccountAddress.ofNat
          (UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩)
            solcAddrMask).toNat) : Value) == .address evm.executionEnv.source) = false by
    simp [BEq.beq, haddr]]

theorem evalExpr_acceptOwnership_zeroAddr (evm : EVM.State) :
    evalExpr? config { contract := contract, locals := ∅ } evm zeroAddr =
      .ok (.address (AccountAddress.ofNat 0)) := by
  simp [zeroAddr, addrSt, evalExpr?, castValue?, EvalResult.bind, EvalResult.ofOption, pure, bind]

theorem evalExpr_acceptOwnership_sender_afterPending (evm : EVM.State) :
    evalExpr? config { contract := contract, locals := ∅ }
      (acceptOwnershipAfterPendingState evm) sender =
        .ok (.address (acceptOwnershipAfterPendingState evm).executionEnv.source) := by
  simp [sender, evalExpr?, envValue, pure]

theorem acceptOwnershipAssignPending (evm : EVM.State) :
    assignStorageRef? config { contract := contract, locals := ∅ } evm .storage pendingOwnerRef
        (.address (AccountAddress.ofNat 0)) =
      .ok ({ contract := contract, locals := ∅ }, acceptOwnershipAfterPendingState evm) := by
  have her : evalStorageRef config { contract := contract, locals := ∅ } evm
      pendingOwnerRef = .ok { base := "_pendingOwner", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, pendingOwnerRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? contract.storage
      ({ base := "_pendingOwner", steps := [] } : EvaledStorageRef) =
      some (.elem .address) := by
    decide
  have hstore :
      storageLocStore evm (addrLoc ⟨1⟩) (.address (AccountAddress.ofNat 0)) =
        some (acceptOwnershipAfterPendingState evm) := by
    simpa [acceptOwnershipAfterPendingState, acceptOwnershipClearPendingWord] using!
      storageLocStore_address_offset0 evm ⟨1⟩ ⟨0⟩ (by decide)
  exact assignStorageRef_storage_scalar_value (hbackend := rfl) (cfg := config) (stele := { contract := contract, locals := ∅ })
    (evm := evm) (evm' := acceptOwnershipAfterPendingState evm) (slot := pendingOwnerRef)
    (er := { base := "_pendingOwner", steps := [] }) (ty := .elem .address)
    (loc := addrLoc ⟨1⟩) (value := .address (AccountAddress.ofNat 0))
    (hbase := by simp) (her := her) (hty := hty) (hloc := by rfl)
    (hleaf := Or.inl ⟨_, rfl⟩) (hstore := hstore)

theorem acceptOwnershipAssignOwner (evm : EVM.State) :
    assignStorageRef? config { contract := contract, locals := ∅ }
        (acceptOwnershipAfterPendingState evm) .storage ownerRef
        (.address (acceptOwnershipAfterPendingState evm).executionEnv.source) =
      .ok ({ contract := contract, locals := ∅ }, acceptOwnershipAfterOwnerState evm) := by
  have her : evalStorageRef config { contract := contract, locals := ∅ }
      (acceptOwnershipAfterPendingState evm) ownerRef =
        .ok { base := "_owner", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, ownerRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? contract.storage
      ({ base := "_owner", steps := [] } : EvaledStorageRef) = some (.elem .address) := by
    decide
  have hstore :
      storageLocStore (acceptOwnershipAfterPendingState evm) (addrLoc ⟨0⟩)
          (.address (acceptOwnershipAfterPendingState evm).executionEnv.source) =
        some (acceptOwnershipAfterOwnerState evm) := by
    have hsource :
        AccountAddress.ofNat
            (UInt256.ofNat (acceptOwnershipAfterPendingState evm).executionEnv.source.val).toNat =
          (acceptOwnershipAfterPendingState evm).executionEnv.source := by
      simpa using! acceptOwnershipSource_ofNat (acceptOwnershipAfterPendingState evm).executionEnv
    rw [← hsource]
    simpa [acceptOwnershipAfterOwnerState] using!
      storageLocStore_address_offset0 (acceptOwnershipAfterPendingState evm) ⟨0⟩
        (UInt256.ofNat (acceptOwnershipAfterPendingState evm).executionEnv.source.val)
        (ownable2StepSourceWord_canonical (acceptOwnershipAfterPendingState evm).executionEnv)
  exact assignStorageRef_storage_scalar_value (hbackend := rfl) (cfg := config) (stele := { contract := contract, locals := ∅ })
    (evm := acceptOwnershipAfterPendingState evm)
    (evm' := acceptOwnershipAfterOwnerState evm) (slot := ownerRef)
    (er := { base := "_owner", steps := [] }) (ty := .elem .address)
    (loc := addrLoc ⟨0⟩)
    (value := .address (acceptOwnershipAfterPendingState evm).executionEnv.source)
    (hbase := by simp) (her := her) (hty := hty) (hloc := by rfl)
    (hleaf := Or.inl ⟨_, rfl⟩) (hstore := hstore)

theorem ownable2StepAcceptOwnershipBodyReturns (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hpending :
      UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩) solcAddrMask =
        UInt256.ofNat evm.executionEnv.source.val)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork config contract evm ∅ acceptOwnershipTransition.body
      (.returned { contract := contract, locals := ∅ } (acceptOwnershipAfterOwnerState evm) none) := by
  refine ExecFuncBody.execBlockOK ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_acceptOwnership_pendingOwner_eq_true evm hpending)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr hperm)
      (evalExpr_acceptOwnership_zeroAddr evm) (acceptOwnershipAssignPending evm)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa [acceptOwnershipAfterPendingState] using hperm))
      (evalExpr_acceptOwnership_sender_afterPending evm)
      (acceptOwnershipAssignOwner evm)) ?_
  exact ExecBlock.nil

/-- Static mode: the body halts at its first write (clearing `_pendingOwner`). -/
theorem ownable2StepAcceptOwnershipBodyStatic (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hpending :
      UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩) solcAddrMask =
        UInt256.ofNat evm.executionEnv.source.val)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork config contract evm ∅ acceptOwnershipTransition.body .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_acceptOwnership_pendingOwner_eq_true evm hpending)) ?_
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (evalExpr_acceptOwnership_zeroAddr evm)
      (acceptOwnershipAssignPending evm) hperm)

theorem ownable2StepAcceptOwnershipBodyReverts_pendingOwner (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hpending :
      UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩) solcAddrMask ≠
        UInt256.ofNat evm.executionEnv.source.val) :
    ExecTransitionBody fork config contract evm ∅ acceptOwnershipTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (evalExpr_acceptOwnership_pendingOwner_eq_false evm hpending))

/-- The `acceptOwnership` success path: with write permission the run returns; in static mode
    it halts at the first `SSTORE` of `_transferOwnership`. -/
theorem ownable2StepX_acceptOwnership_success {σ A I} {g : Sat256}
    (hpending :
      UInt256.land (acceptOwnershipPendingOwnerWord σ I) solcAddrMask =
        ownable2StepSourceWord I)
    (hreach : ∃ k C, RD fork ownable2StepBenchBytecode I g
      (initState σ g A I) ⟨99⟩ [ownable2StepSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    (I.perm = true ∧ RDret fork ownable2StepBenchBytecode g (initState σ g A I)
      (acceptOwnershipAfterOwnerMap σ I) ByteArray.empty)
    ∨ (I.perm = false ∧ RDstatic fork ownable2StepBenchBytecode g (initState σ g A I)) := by
  obtain ⟨_, _, rd99⟩ := hreach
  have rd202 := ownable2StepBench_block_99 (by rd_stack) rd99
  obtain ⟨_, _, rd263⟩ := ownable2StepBench_block_202_taken (by rd_stack)
    (by
      rw [ownable2StepMask_eq]
      show UInt256.eq (ownable2StepSourceWord I)
        (UInt256.land solcAddrMask (acceptOwnershipPendingOwnerWord σ I)) ≠ _
      rw [Reasoning.Theory.u256_land_comm, hpending, u256_eq_refl]
      decide) rd202
  have rd431 := ownable2StepBench_block_263 (by rd_stack) rd263
  by_cases hp : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hp
    exact Or.inr ⟨hpf, ownable2StepTransferStatic431 rd431 hpf (by rd_stack)⟩
  refine Or.inl ⟨hp, ?_⟩
  obtain ⟨_, _, rd272⟩ := ownable2StepBench_block_431 (by rd_stack) hp rd431
  have rd272' := ownable2StepBench_block_272 (by rd_stack) (by jump_dest) rd272
  have rd97 := ownable2StepBench_block_272 (by rd_stack) (by jump_dest) rd272'
  have r := ownable2StepBench_block_97 (by rd_stack) rd97
  rw [ownable2StepMask_eq, ownable2StepClearMask_eq, ownable2StepSetMask_eq] at r
  exact r

/-- The `acceptOwnership` caller check fails: revert with `OwnableUnauthorizedAccount`
    (blocks 202, 223, 254). -/
theorem ownable2StepX_acceptOwnership_revert_pendingOwner {σ A I} {g : Sat256}
    (hpending :
      UInt256.land (acceptOwnershipPendingOwnerWord σ I) solcAddrMask ≠
        ownable2StepSourceWord I)
    (hreach : ∃ k C, RD fork ownable2StepBenchBytecode I g
      (initState σ g A I) ⟨99⟩ [ownable2StepSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork ownable2StepBenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, rd99⟩ := hreach
  have rd202 := ownable2StepBench_block_99 (by rd_stack) rd99
  obtain ⟨_, _, rd223⟩ := ownable2StepBench_block_202_fallthrough (by rd_stack)
    (by
      rw [ownable2StepMask_eq]
      show UInt256.eq (ownable2StepSourceWord I)
        (UInt256.land solcAddrMask (acceptOwnershipPendingOwnerWord σ I)) = _
      rw [Reasoning.Theory.u256_land_comm]
      exact u256_eq_of_ne (fun e => hpending e.symm)) rd202
  exact ownable2StepBench_block_254 (by rd_stack) (ownable2StepBench_block_223 (by rd_stack) rd223)

theorem ownable2StepAcceptOwnershipSelector_size {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x79, 0xba, 0x50, 0x97]⟩) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x79, 0xba, 0x50, 0x97]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem ownable2StepDispatch_acceptOwnership {cd : ByteArray}
    (hsel : ((⟨#[0x79, 0xba, 0x50, 0x97]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg contract cd = some acceptOwnershipTransition := by
  refine dispatchMsg_eq_some_of_split (pre := [])
    (post := [ownerTransition, pendingOwnerTransition, renounceOwnershipTransition,
      transferOwnershipTransition])
    rfl rfl ?_ (by rw [selectorOf, acceptOwnershipSelectorBytes]; exact hsel)
  intro t ht
  simp at ht

theorem ownable2StepDecode_acceptOwnership {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    decodeCalldata (acceptOwnershipTransition.params.map Param.name)
      (transitionSignature acceptOwnershipTransition).paramTypes I.calldata = some ∅ := by
  show decodeCalldata [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

theorem ownable2StepAcceptOwnershipBody {σ A I}
    {g : UInt256}
    (hcode : I.code = ownable2StepBenchBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x79, 0xba, 0x50, 0x97]⟩)
    (hreach : ∃ k C, RD fork ownable2StepBenchBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨99⟩
      [ownable2StepSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C) :
    runtimeRefinementFor fork config contract σ g A I := by
  have _hsize : I.calldata.size < UInt256.size := hsize
  have hsz := ownable2StepAcceptOwnershipSelector_size hsel
  have hd := ownable2StepDispatch_acceptOwnership (cd := I.calldata) hsel
  have hdec := ownable2StepDecode_acceptOwnership (I := I) hsz
  let evmS := initState σ (Sat256.ofUInt256 g) A I
  by_cases hpending :
      UInt256.land (acceptOwnershipPendingOwnerWord σ I) solcAddrMask =
        ownable2StepSourceWord I
  · have hpendingStele :
        UInt256.land (Stele.EVM.storageLoad evmS evmS.executionEnv.codeOwner ⟨1⟩) solcAddrMask =
          UInt256.ofNat evmS.executionEnv.source.val := by
      simpa [evmS, initState, Stele.EVM.storageLoad, State.lookupAccount,
        acceptOwnershipPendingOwnerWord, ownable2StepSourceWord] using! hpending
    by_cases hperm : I.perm = true
    · have hbody := ownable2StepAcceptOwnershipBodyReturns (fork := fork) (hperm := hperm) evmS
        (by simp only [evmS, initState]; exact hwv) hpendingStele
      exact (permSplit_true hperm (ownable2StepX_acceptOwnership_success
          (g := Sat256.ofUInt256 g) hpending hreach))
        |>.reEquivExecutionGen hcode hd hdec hbody
          (by
            rw [acceptOwnershipAfterOwnerState_accountMap,
              acceptOwnershipAfterPendingState_accountMap]
            simp [evmS, initState, acceptOwnershipAfterOwnerMap, acceptOwnershipAfterPendingMap,
              acceptOwnershipPendingOwnerWord, acceptOwnershipOwnerWordAfterPending,
              acceptOwnershipSetOwnerWord, acceptOwnershipAfterPendingState_accountMap,
              acceptOwnershipAfterPendingState_executionEnv, Stele.EVM.storageLoad,
              State.lookupAccount, Account.lookupStorage, acceptOwnershipSourceWord])
          (returnEquiv.fallthrough rfl rfl (by
            simp [acceptOwnershipTransition, encodeReturnValues?, encodeABIValues?, encodeABIValuesFrom?,
              abiTupleHeadSize?]; rfl))
    · have hpf : I.perm = false := by simpa using hperm
      have hbody := ownable2StepAcceptOwnershipBodyStatic (fork := fork) evmS
        (by simp only [evmS, initState]; exact hwv) hpendingStele
        (by simp only [evmS, initState]; exact hpf)
      exact (permSplit_false hpf (ownable2StepX_acceptOwnership_success
          (g := Sat256.ofUInt256 g) hpending hreach))
        |>.reEquivStaticHalt hcode hd hdec hbody
  · have hpendingStele :
        UInt256.land (Stele.EVM.storageLoad evmS evmS.executionEnv.codeOwner ⟨1⟩) solcAddrMask ≠
          UInt256.ofNat evmS.executionEnv.source.val := by
      intro h
      apply hpending
      simpa [evmS, initState, Stele.EVM.storageLoad, State.lookupAccount,
        acceptOwnershipPendingOwnerWord, ownable2StepSourceWord] using! h
    have hbody := ownable2StepAcceptOwnershipBodyReverts_pendingOwner (fork := fork) evmS
      (by simp only [evmS, initState]; exact hwv) hpendingStele
    exact (ownable2StepX_acceptOwnership_revert_pendingOwner (g := Sat256.ofUInt256 g)
        hpending hreach)
      |>.reEquivExecutionRevert hcode hd hdec hbody

end OpenZeppelinBench.Ownable2Step
