import Reasoning.Storage
import Reasoning.WordArithmetic
import Examples.BlindAuction.Beneficiary
import Examples.BlindAuction.Ended
import Examples.BlindAuction.Storage
import Examples.BlindAuction.RuntimeSegments
import Reasoning.SteleBody
import Reasoning.ExternalCall

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace BlindAuction

/-! ## `auctionEnd()` local bridge facts -/

def auctionEndTimestampWord (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat I.block.time

def auctionEndRevealEndWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨2⟩ ⟨0⟩)

def auctionEndBeneficiaryRawWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨0⟩ ⟨0⟩)

def auctionEndBeneficiaryWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (auctionEndBeneficiaryRawWord σ I) solcAddrMask

def auctionEndHighestBidderRawWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨5⟩ ⟨0⟩)

def auctionEndWinnerWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (auctionEndHighestBidderRawWord σ I) solcAddrMask

def auctionEndHighestBidWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨6⟩ ⟨0⟩)

def auctionEndEndedRawWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨3⟩ ⟨0⟩)

def auctionEndEndedWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (auctionEndEndedRawWord σ I) ⟨255⟩

def auctionEndSetEndedWord (old : UInt256) : UInt256 :=
  UInt256.lor (UInt256.land old (UInt256.lnot ⟨255⟩)) ⟨1⟩

def auctionEndAfterEndedMap (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner σ ⟨3⟩ (auctionEndSetEndedWord (auctionEndEndedRawWord σ I))

def auctionEndEventMemWinner (σ : AccountMap) (I : ExecutionEnv) : ByteArray :=
  (UInt256.toByteArray (auctionEndWinnerWord σ I)).write 0 solcFreePtrMem 128 32

def auctionEndEventMem (σ : AccountMap) (I : ExecutionEnv) : ByteArray :=
  (UInt256.toByteArray (auctionEndHighestBidWord σ I)).write 0
    (auctionEndEventMemWinner σ I) 160 32

def auctionEndAfterEndedState (evm : EVM.State) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨3⟩
    (auctionEndSetEndedWord (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩))

def auctionEndBeneficiaryRawWordState (evm : EVM.State) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩

def auctionEndBeneficiaryWordState (evm : EVM.State) : UInt256 :=
  UInt256.land (auctionEndBeneficiaryRawWordState evm) solcAddrMask

def auctionEndHighestBidWordState (evm : EVM.State) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨6⟩

def auctionEndEndedRawWordState (evm : EVM.State) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩

def auctionEndEndedWordState (evm : EVM.State) : UInt256 :=
  UInt256.land (auctionEndEndedRawWordState evm) ⟨255⟩

def auctionEndCallStore (success : Bool) (out : ByteArray) : Store :=
  ((∅ : Store).insert "success" (.bool success)).insert "_data" (.bytes out)

theorem auctionEndEventMemWinner_size (σ : AccountMap) (I : ExecutionEnv) :
    (auctionEndEventMemWinner σ I).size = 160 := by
  simpa [auctionEndEventMemWinner, solcReturnMem] using
    solcReturnMem_size (auctionEndWinnerWord σ I)

theorem auctionEndEventMem_size (σ : AccountMap) (I : ExecutionEnv) :
    (auctionEndEventMem σ I).size = 192 := by
  unfold auctionEndEventMem
  rw [toByteArray_write_eq _ _ 160 (by rw [auctionEndEventMemWinner_size])
      (by rw [auctionEndEventMemWinner_size]; exact lt_usize _ (by norm_num)),
    ByteArray.size_append, ByteArray.size_append, auctionEndEventMemWinner_size,
    zeroes_ofNat_size _ (by norm_num), toByteArray_size]

theorem auctionEndEventMem_read64 (σ : AccountMap) (I : ExecutionEnv) :
    (auctionEndEventMem σ I).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold auctionEndEventMem
  rw [write32_read_below _ _ 160 64 (by rw [toByteArray_size])
    (by rw [auctionEndEventMemWinner_size]) (by omega)]
  simpa [auctionEndEventMemWinner, solcReturnMem] using
    solcReturnMem_read64 (auctionEndWinnerWord σ I)

theorem auctionEndEventMem_mload64 (σ : AccountMap) (I : ExecutionEnv) :
    (if (⟨64⟩ : UInt256).toNat ≥ (auctionEndEventMem σ I).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian ((auctionEndEventMem σ I).readWithPadding
         (⟨64⟩ : UInt256).toNat 32))) = ⟨128⟩ :=
  mloadFreePtrValue (by rw [auctionEndEventMem_size]; decide)
    (auctionEndEventMem_read64 σ I)


theorem auctionEndCallStore_success_get (success : Bool) (out : ByteArray) :
    (auctionEndCallStore success out)["success"]? = some (.bool success) := by
  change (auctionEndCallStore success out).get? "success" = some (.bool success)
  unfold auctionEndCallStore
  rw [store_get_ne]
  · exact store_get_self _ _ _
  · decide

theorem evalExpr_auctionEnd_revealEnd (evm : EVM.State) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ } evm
      (.storage revealEndRef) =
        .ok (.int (Int.ofNat (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨2⟩).toNat)) := by
  have her : evalStorageRef blindAuctionConfig
      { contract := blindAuctionContract, locals := ∅ } evm revealEndRef =
      .ok { base := "revealEnd", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, revealEndRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? blindAuctionContract.storage
      ({ base := "revealEnd", steps := [] } : EvaledStorageRef) =
      some (.elem (.int uint256Int)) := by
    decide
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int) (hbase := by simp) (her := her)
    (hty := hty) (hloc := blindAuctionConfig_storage_revealEnd)]
  erw [storageLocLoad_uint256]

theorem evalExpr_auctionEnd_beneficiary (evm : EVM.State) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ } evm
      (.storage beneficiaryRef) =
        .ok (.address (AccountAddress.ofNat (auctionEndBeneficiaryWordState evm).toNat)) := by
  have her : evalStorageRef blindAuctionConfig
      { contract := blindAuctionContract, locals := ∅ } evm beneficiaryRef =
      .ok { base := "beneficiary", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, beneficiaryRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? blindAuctionContract.storage
      ({ base := "beneficiary", steps := [] } : EvaledStorageRef) = some (.elem .address) := by
    decide
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .address) (hbase := by simp) (her := her)
    (hty := hty) (hloc := blindAuctionConfig_storage_beneficiary)]
  erw [storageLocLoad_address_offset0]
  rfl

theorem evalExpr_auctionEnd_highestBid (evm : EVM.State) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ } evm
      (.storage highestBidRef) =
        .ok (.int (Int.ofNat (auctionEndHighestBidWordState evm).toNat)) := by
  have her : evalStorageRef blindAuctionConfig
      { contract := blindAuctionContract, locals := ∅ } evm highestBidRef =
      .ok { base := "highestBid", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, highestBidRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? blindAuctionContract.storage
      ({ base := "highestBid", steps := [] } : EvaledStorageRef) =
      some (.elem (.int uint256Int)) := by
    decide
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int) (hbase := by simp) (her := her)
    (hty := hty) (hloc := blindAuctionConfig_storage_highestBid)]
  erw [storageLocLoad_uint256]
  rfl

theorem evalExpr_auctionEnd_ended_false (evm : EVM.State)
    (hzero : auctionEndEndedWordState evm = ⟨0⟩) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ } evm
      (.storage endedRef) = .ok (.bool false) := by
  have her : evalStorageRef blindAuctionConfig
      { contract := blindAuctionContract, locals := ∅ } evm endedRef =
      .ok { base := "ended", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, endedRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? blindAuctionContract.storage
      ({ base := "ended", steps := [] } : EvaledStorageRef) = some (.elem .bool) := by
    decide
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .bool) (hbase := by simp) (her := her)
    (hty := hty) (hloc := blindAuctionConfig_storage_ended)]
  simpa [auctionEndEndedWordState, auctionEndEndedRawWordState] using!
    storageLocLoad_bool_offset0_false evm ⟨3⟩ hzero

theorem evalExpr_auctionEnd_ended_true (evm : EVM.State)
    (hnz : auctionEndEndedWordState evm ≠ ⟨0⟩) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ } evm
      (.storage endedRef) = .ok (.bool true) := by
  have her : evalStorageRef blindAuctionConfig
      { contract := blindAuctionContract, locals := ∅ } evm endedRef =
      .ok { base := "ended", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, endedRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? blindAuctionContract.storage
      ({ base := "ended", steps := [] } : EvaledStorageRef) = some (.elem .bool) := by
    decide
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .bool) (hbase := by simp) (her := her)
    (hty := hty) (hloc := blindAuctionConfig_storage_ended)]
  simpa [auctionEndEndedWordState, auctionEndEndedRawWordState] using!
    storageLocLoad_bool_offset0_true evm ⟨3⟩ hnz

theorem evalExpr_auctionEnd_time_true (evm : EVM.State)
    (htime :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨2⟩).toNat <
        (UInt256.ofNat evm.executionEnv.block.time).toNat) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ } evm
      (.binary .gt now (.storage revealEndRef)) = .ok (.bool true) := by
  simp only [evalExpr?, now, envValue, evalExpr_auctionEnd_revealEnd, bind,
    EvalResult.bind, pure]
  simpa [evalBinaryOp?, UInt256.toNat] using htime

theorem evalExpr_auctionEnd_time_false (evm : EVM.State)
    (htime :
      (UInt256.ofNat evm.executionEnv.block.time).toNat ≤
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨2⟩).toNat) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ } evm
      (.binary .gt now (.storage revealEndRef)) = .ok (.bool false) := by
  simp only [evalExpr?, now, envValue, evalExpr_auctionEnd_revealEnd, bind,
    EvalResult.bind, pure]
  simpa [evalBinaryOp?, UInt256.toNat] using htime

theorem evalExpr_auctionEnd_not_ended_true (evm : EVM.State)
    (hzero : auctionEndEndedWordState evm = ⟨0⟩) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ } evm
      (.unary .not (.storage endedRef)) = .ok (.bool true) := by
  rw [evalExpr?]
  rw [evalExpr_auctionEnd_ended_false evm hzero]
  rfl

theorem evalExpr_auctionEnd_not_ended_false (evm : EVM.State)
    (hnz : auctionEndEndedWordState evm ≠ ⟨0⟩) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ } evm
      (.unary .not (.storage endedRef)) = .ok (.bool false) := by
  rw [evalExpr?]
  rw [evalExpr_auctionEnd_ended_true evm hnz]
  rfl

theorem evalExpr_auctionEnd_emptyBytes (evm : EVM.State) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ } evm
      (.newBytes (.intLit 0)) = .ok (.bytes ByteArray.empty) := by
  simp [evalExpr?, pure, bind, EvalResult.bind]
  rfl

theorem evalExpr_auctionEnd_success (evm : EVM.State) (success : Bool) (out : ByteArray) :
    evalExpr? blindAuctionConfig
      { contract := blindAuctionContract, locals := auctionEndCallStore success out } evm
      (.var "success") = .ok (.bool success) := by
  rw [evalExpr?]
  simp [EvalResult.ofOption, auctionEndCallStore_success_get]

theorem auctionEndAssignEnded (evm : EVM.State) :
    assignStorageRef? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ } evm
      .storage endedRef (.bool true) =
        .ok ({ contract := blindAuctionContract, locals := ∅ }, auctionEndAfterEndedState evm) := by
  apply assignStorageRef_storage_scalar_value (hbackend := rfl) (hleaf := Or.inl ⟨_, rfl⟩) (ty := boolSt)
      (hbase := by simp)
      (her := by
        simp [evalStorageRef, evalStorageRefSteps, endedRef, EvalResult.bind, pure, bind])
      (hty := by decide)
      (hloc := blindAuctionConfig_storage_ended)
  erw [storageLocStore_bool_true_offset0]
  rfl

theorem blindAuctionAuctionEndBodyReverts_time (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (htime :
      (UInt256.ofNat evm.executionEnv.block.time).toNat ≤
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨2⟩).toNat) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm ∅
      auctionEndTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  unfold auctionEndTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  exact ExecBlock.consRevert (ExecStmt.requireFalse (evalExpr_auctionEnd_time_false evm htime))

theorem blindAuctionAuctionEndBodyReverts_ended (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (htime :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨2⟩).toNat <
        (UInt256.ofNat evm.executionEnv.block.time).toNat)
    (hnz : auctionEndEndedWordState evm ≠ ⟨0⟩) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm ∅
      auctionEndTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  unfold auctionEndTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalExpr_auctionEnd_time_true evm htime)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (evalExpr_auctionEnd_not_ended_false evm hnz))

theorem blindAuctionAuctionEndBodyReverts_callFailure
    (evm evm' : EVM.State) (out : ByteArray)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (htime :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨2⟩).toNat <
        (UInt256.ofNat evm.executionEnv.block.time).toNat)
    (hended : auctionEndEndedWordState evm = ⟨0⟩)
    (hcall :
      callViaEVM fork (auctionEndAfterEndedState evm)
        (EVM.address
          (AccountAddress.ofNat
            (auctionEndBeneficiaryWordState (auctionEndAfterEndedState evm)).toNat))
        (Int.ofNat (auctionEndHighestBidWordState (auctionEndAfterEndedState evm)).toNat)
        ByteArray.empty (false, evm', out))
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm ∅
      auctionEndTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  unfold auctionEndTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalExpr_auctionEnd_time_true evm htime)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_auctionEnd_not_ended_true evm hended)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr hperm)
      (by simp [evalExpr?, pure]) (auctionEndAssignEnded evm)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.lowLevelCallFailure
      (hperm := Or.inr (by simpa [auctionEndAfterEndedState] using hperm))
      (evalExpr_auctionEnd_beneficiary (auctionEndAfterEndedState evm))
      (evalExpr_auctionEnd_highestBid (auctionEndAfterEndedState evm))
      (evalExpr_auctionEnd_emptyBytes (auctionEndAfterEndedState evm)) hcall) ?_
  exact ExecBlock.consRevert (ExecStmt.requireFalse (evalExpr_auctionEnd_success evm' false out))

theorem blindAuctionAuctionEndBodyStatic
    (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (htime :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨2⟩).toNat <
        (UInt256.ofNat evm.executionEnv.block.time).toNat)
    (hended : auctionEndEndedWordState evm = ⟨0⟩)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm ∅
      auctionEndTransition.body .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  unfold auctionEndTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalExpr_auctionEnd_time_true evm htime)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_auctionEnd_not_ended_true evm hended)) ?_
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (by simp [evalExpr?, pure]) (auctionEndAssignEnded evm) hperm)

theorem blindAuctionAuctionEndBodyReturns_callSuccess
    (evm evm' : EVM.State) (out : ByteArray)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (htime :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨2⟩).toNat <
        (UInt256.ofNat evm.executionEnv.block.time).toNat)
    (hended : auctionEndEndedWordState evm = ⟨0⟩)
    (hcall :
      callViaEVM fork (auctionEndAfterEndedState evm)
        (EVM.address
          (AccountAddress.ofNat
            (auctionEndBeneficiaryWordState (auctionEndAfterEndedState evm)).toNat))
        (Int.ofNat (auctionEndHighestBidWordState (auctionEndAfterEndedState evm)).toNat)
        ByteArray.empty (true, evm', out))
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm ∅ auctionEndTransition.body
      (.returned { contract := blindAuctionContract, locals := auctionEndCallStore true out }
        evm' none) := by
  refine ExecFuncBody.execBlockOK ?_
  unfold auctionEndTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalExpr_auctionEnd_time_true evm htime)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_auctionEnd_not_ended_true evm hended)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr hperm)
      (by simp [evalExpr?, pure]) (auctionEndAssignEnded evm)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.lowLevelCallSuccess
      (hperm := Or.inr (by simpa [auctionEndAfterEndedState] using hperm))
      (evalExpr_auctionEnd_beneficiary (auctionEndAfterEndedState evm))
      (evalExpr_auctionEnd_highestBid (auctionEndAfterEndedState evm))
      (evalExpr_auctionEnd_emptyBytes (auctionEndAfterEndedState evm)) hcall) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_auctionEnd_success evm' true out)) ?_
  exact ExecBlock.nil

theorem auctionEndAfterEndedState_accountMap (evm : EVM.State) :
    (auctionEndAfterEndedState evm).accountMap =
      sstoreAccountMap evm.executionEnv.codeOwner evm.accountMap ⟨3⟩
        (auctionEndSetEndedWord (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩)) := by
  simp [auctionEndAfterEndedState, storageStore_accountMap]

theorem auctionEndAfterEndedState_executionEnv (evm : EVM.State) :
    (auctionEndAfterEndedState evm).executionEnv = evm.executionEnv := by
  simp [auctionEndAfterEndedState, storageStore_executionEnv]

theorem auctionEndAfterEndedState_substate (evm : EVM.State) :
    (auctionEndAfterEndedState evm).substate = evm.substate := by
  unfold auctionEndAfterEndedState Stele.EVM.storageStore State.lookupAccount
  cases evm.accountMap.get? evm.executionEnv.codeOwner <;> simp [Option.option, State.setAccount]

theorem auctionEndAfterEndedState_accountMap_init {σ A I} {g : Sat256} :
    (auctionEndAfterEndedState (initState σ g A I)).accountMap =
      auctionEndAfterEndedMap σ I := by
  simp [auctionEndAfterEndedState_accountMap, auctionEndAfterEndedMap,
    auctionEndEndedRawWord, initState, Stele.EVM.storageLoad, State.lookupAccount,
    Account.lookupStorage]

theorem auctionEndBeneficiaryWordState_afterEnded_init {σ A I} {g : Sat256} :
    auctionEndBeneficiaryWordState
      (auctionEndAfterEndedState (initState σ g A I)) =
      auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I := by
  unfold auctionEndBeneficiaryWordState auctionEndBeneficiaryRawWordState
    auctionEndBeneficiaryWord auctionEndBeneficiaryRawWord
  unfold Stele.EVM.storageLoad State.lookupAccount Account.lookupStorage
  rw [auctionEndAfterEndedState_executionEnv, auctionEndAfterEndedState_accountMap_init]
  simp [initState]

theorem auctionEndHighestBidWordState_afterEnded_init {σ A I} {g : Sat256} :
    auctionEndHighestBidWordState
      (auctionEndAfterEndedState (initState σ g A I)) =
      auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I := by
  unfold auctionEndHighestBidWordState auctionEndHighestBidWord
  unfold Stele.EVM.storageLoad State.lookupAccount Account.lookupStorage
  rw [auctionEndAfterEndedState_executionEnv, auctionEndAfterEndedState_accountMap_init]
  simp [initState]

theorem auctionEndAfterEndedState_balance_init {σ A I} {g : Sat256} :
    (auctionEndAfterEndedMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩ (·.balance)) =
      ((auctionEndAfterEndedState (initState σ g A I)).accountMap.get?
        (auctionEndAfterEndedState (initState σ g A I)).executionEnv.codeOwner
          |>.elim ⟨0⟩ (·.balance)) := by
  rw [auctionEndAfterEndedState_executionEnv, auctionEndAfterEndedState_accountMap_init]
  rfl

open blindAuctionBlocks in
theorem blindAuctionX_auctionEnd_nonpayable {σ A I} {g : Sat256}
    (hwv : I.weiValue ≠ ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨256⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork blindAuctionBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  exact blindAuction_block_264 (by rd_stack)
    (blindAuction_block_256_fallthrough (by rd_stack) (isZero_eq_zero_of_ne hwv) r0)

open blindAuctionBlocks in
theorem blindAuctionX_auctionEndToBody {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨256⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨566⟩ [⟨276⟩, blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, r0⟩ := hreach
  exact ⟨_, _, blindAuction_block_267 (by rd_stack)
    (blindAuction_block_256_taken (by rd_stack) (by rw [hwv]; decide) r0)⟩

open blindAuctionBlocks in
theorem blindAuctionX_auctionEnd_timeRevert {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨256⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndTimestampWord I).toNat ≤ (auctionEndRevealEndWord σ I).toNat) :
    RDrev fork blindAuctionBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := blindAuctionX_auctionEndToBody
    (σ := σ) (A := A) (I := I) (g := g) hwv hreach
  obtain ⟨_, _, r1⟩ := blindAuction_block_566_fallthrough (by rd_stack)
    (show UInt256.gt (auctionEndTimestampWord I) (auctionEndRevealEndWord σ I) = _
      from ugt_zero htime) r0
  exact blindAuction_block_600 (by rd_stack) (blindAuction_block_577 (by rd_stack) r1)

open blindAuctionBlocks in
theorem blindAuctionX_auctionEnd_afterTime {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨256⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndRevealEndWord σ I).toNat < (auctionEndTimestampWord I).toNat) :
    ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨609⟩
      [auctionEndRevealEndWord σ I, ⟨276⟩, blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, r0⟩ := blindAuctionX_auctionEndToBody
    (σ := σ) (A := A) (I := I) (g := g) hwv hreach
  obtain ⟨_, _, r1⟩ := blindAuction_block_566_taken (by rd_stack)
    (show UInt256.gt (auctionEndTimestampWord I) (auctionEndRevealEndWord σ I) ≠ _
      by rw [ugt_one htime]; decide) r0
  exact ⟨_, _, r1⟩

open blindAuctionBlocks in
theorem blindAuctionX_auctionEnd_endedRevert {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨256⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndRevealEndWord σ I).toNat < (auctionEndTimestampWord I).toNat)
    (hended : auctionEndEndedWord σ I ≠ ⟨0⟩) :
    RDrev fork blindAuctionBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := blindAuctionX_auctionEnd_afterTime
    (σ := σ) (A := A) (I := I) (g := g) hwv hreach htime
  obtain ⟨_, _, r1⟩ := blindAuction_block_609_fallthrough (by rd_stack)
    (by rw [u256_land_comm]; exact isZero_eq_zero_of_ne hended) r0
  exact blindAuction_block_621 (by rd_stack) r1

open blindAuctionBlocks in
theorem blindAuctionX_auctionEnd_afterNotEnded {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨256⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndRevealEndWord σ I).toNat < (auctionEndTimestampWord I).toNat)
    (hended : auctionEndEndedWord σ I = ⟨0⟩) :
    ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨645⟩
      [auctionEndRevealEndWord σ I, ⟨276⟩, blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, r0⟩ := blindAuctionX_auctionEnd_afterTime
    (σ := σ) (A := A) (I := I) (g := g) hwv hreach htime
  exact blindAuction_block_609_taken (by rd_stack)
    (by rw [u256_land_comm]; exact show UInt256.isZero (auctionEndEndedWord σ I) ≠ _
      by rw [hended]; decide) r0

open blindAuctionBlocks in
/-- With a static context, `auctionEnd` halts at the `LOG1` of `AuctionEnded` (pc 719). -/
theorem blindAuctionX_auctionEnd_static {σ A I} {g : Sat256}
    (hpf : I.perm = false) (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨256⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndRevealEndWord σ I).toNat < (auctionEndTimestampWord I).toNat)
    (hended : auctionEndEndedWord σ I = ⟨0⟩) :
    RDstatic fork blindAuctionBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := blindAuctionX_auctionEnd_afterNotEnded
    (σ := σ) (A := A) (I := I) (g := g) hwv hreach htime hended
  obtain ⟨_, _, r1⟩ := blindAuction_seg_645_719 (by rd_stack) r0
  simp only [rd_block] at r1
  exact r1.log1Static hpf
    ((Examples.BlindAuction.Bytecode.decodes_code (t := 645) rfl).drop 34 719 rfl).head
    (by rd_stack)

open blindAuctionBlocks in
theorem blindAuctionX_auctionEnd_toCall {σ A I} {g : Sat256}
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨256⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndRevealEndWord σ I).toNat < (auctionEndTimestampWord I).toNat)
    (hended : auctionEndEndedWord σ I = ⟨0⟩) :
    ∃ gasArg k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨766⟩
      [gasArg, auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I,
        auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I,
        ⟨128⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, ⟨128⟩,
        auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I,
        auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I,
        ⟨0⟩, auctionEndRevealEndWord σ I, ⟨276⟩, blindAuctionSelWord I]
      (auctionEndEventMem σ I) (UInt256.ofNat 6) ByteArray.empty
      (auctionEndAfterEndedMap σ I) k C := by
  obtain ⟨_, _, r0⟩ := blindAuctionX_auctionEnd_afterNotEnded
    (σ := σ) (A := A) (I := I) (g := g) hwv hreach htime hended
  obtain ⟨_, _, r1⟩ := blindAuction_block_645 (by rd_stack) hperm r0
  simp only [rd_block, ba_memLoad64_solcFreePtrMem, ba_addrMask] at r1
  have hM : ((σ.get? I.codeOwner |>.option (⟨0⟩ : UInt256)
        (fun ac => ac.storage.getD (UInt256.ofNat 6) (⟨0⟩ : UInt256))).toByteArray.write 0
      ((UInt256.land (σ.get? I.codeOwner |>.option (⟨0⟩ : UInt256)
        (fun ac => ac.storage.getD (UInt256.ofNat 5) (⟨0⟩ : UInt256))) solcAddrMask).toByteArray.write
        0 solcFreePtrMem (⟨128⟩ : UInt256).toNat 32)
      ((⟨128⟩ : UInt256) + (UInt256.ofNat 32)).toNat 32) = auctionEndEventMem σ I := rfl
  have hσ : sstoreAccountMap I.codeOwner σ (UInt256.ofNat 3) (UInt256.lor (UInt256.ofNat 1)
      (UInt256.land (UInt256.lnot (UInt256.ofNat 255)) (σ.get? I.codeOwner |>.option
        (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))))) =
      auctionEndAfterEndedMap σ I := by
    rw [u256_lor_comm, u256_land_comm]; rfl
  have hml : memLoad (UInt256.ofNat 64) (auctionEndEventMem σ I) = ⟨128⟩ :=
    auctionEndEventMem_mload64 σ I
  rw [hM, hσ, hml] at r1
  have r2 := blindAuction_block_754 (by rd_stack) r1
  simp only [rd_block, hml] at r2
  exact ⟨_, _, _, r2.baCast rfl rfl (by decide) rfl⟩

theorem blindAuctionX_auctionEnd_callMade {σ A I} {g : Sat256}
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨256⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndRevealEndWord σ I).toNat < (auctionEndTimestampWord I).toNat)
    (hended : auctionEndEndedWord σ I = ⟨0⟩)
    (hbalance : auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I ≤
      (auctionEndAfterEndedMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩ (·.balance)))
    (hdepth : I.depth.val < 1024) :
    ∃ (σ' : AccountMap)
      (z : Bool) (o : ByteArray) (A_in : Substate) (callGas : UInt256) (k C : ℕ),
      (∃ (g'' : UInt256) (A' : Substate),
        (σ', g'', A', z, o) = Ethereum.EVM.Θ fork (auctionEndAfterEndedMap σ I) A_in
          (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner))
          (AccountAddress.ofUInt256 (auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I))
          (toExecute fork (auctionEndAfterEndedMap σ I)
            (AccountAddress.ofUInt256 (auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I)))
          callGas
          (auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I)
          (auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I)
          ByteArray.empty (I.depth + 1) I.block I.tx I.perm)
      ∧ RD fork blindAuctionBytecode I g (initState σ g A I) ⟨767⟩
          [(if z then ⟨1⟩ else ⟨0⟩), ⟨128⟩,
            auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I,
            auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I,
            ⟨0⟩, auctionEndRevealEndWord σ I, ⟨276⟩, blindAuctionSelWord I]
          (auctionEndEventMem σ I) (UInt256.ofNat 6) o
          σ' k C := by
  obtain ⟨gasArg, _, _, rd766⟩ := blindAuctionX_auctionEnd_toCall
    (σ := σ) (A := A) (I := I) (g := g)
    hperm hwv hreach htime hended
  obtain ⟨σ', z, o, A_in, callGas, k', C', hΘ, rd767₀, _hosz⟩ :=
    rd766.callValueMade
      ((Examples.BlindAuction.Bytecode.decodes_code (t := 754) rfl).drop 11 766 rfl).head hperm hbalance hdepth (by evm_ov)
  have hmin : (min (⟨0⟩ : UInt256) (UInt256.ofNat o.size)).toNat = 0 := by
    have hle : (⟨0⟩ : UInt256) ≤ UInt256.ofNat o.size := by
      show (0 : Nat) ≤ (UInt256.ofNat o.size).val.val
      exact Nat.zero_le _
    simp [min, hle]
  have hcd : (auctionEndEventMem σ I).readWithPadding
      (⟨128⟩ : UInt256).toNat (⟨0⟩ : UInt256).toNat = ByteArray.empty := by
    exact byteArray_readWithPadding_zero _ _
  have hΘ' : ∃ (g'' : UInt256) (A' : Substate),
      (σ', g'', A', z, o) = Ethereum.EVM.Θ fork (auctionEndAfterEndedMap σ I) A_in
        (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner))
        (AccountAddress.ofUInt256 (auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I))
        (toExecute fork (auctionEndAfterEndedMap σ I)
          (AccountAddress.ofUInt256 (auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I)))
        callGas
        (auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I)
        (auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I)
        ByteArray.empty (I.depth + 1) I.block I.tx I.perm := by
    rcases hΘ with ⟨g'', A', hΘeq⟩
    refine ⟨g'', A', ?_⟩
    rw [hcd] at hΘeq
    exact hΘeq
  have haw : UInt256.ofNat
      (MachineState.M (MachineState.M (UInt256.ofNat 6).toNat (⟨128⟩ : UInt256).toNat
        (⟨0⟩ : UInt256).toNat) (⟨128⟩ : UInt256).toNat (⟨0⟩ : UInt256).toNat) =
      (UInt256.ofNat 6) := by
    decide
  refine ⟨σ', z, o, A_in, callGas, k', C', hΘ', ?_⟩
  rw [hmin, byteArray_write_len_zero, haw] at rd767₀
  simpa [initState] using! rd767₀

theorem blindAuctionX_auctionEnd_callDepthRevert {σ A I} {g : Sat256}
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨256⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndRevealEndWord σ I).toNat < (auctionEndTimestampWord I).toNat)
    (hended : auctionEndEndedWord σ I = ⟨0⟩)
    (hdepth : I.depth = 1024) :
    RDrev fork blindAuctionBytecode g (initState σ g A I) := by
  obtain ⟨gasArg, _, _, rd766⟩ := blindAuctionX_auctionEnd_toCall
    (σ := σ) (A := A) (I := I) (g := g)
    hperm hwv hreach htime hended
  obtain ⟨_, _, rd767⟩ := rd766.callValueDepthLimit hperm
    ((Examples.BlindAuction.Bytecode.decodes_code (t := 754) rfl).drop 11 766 rfl).head hdepth (by evm_ov)
  exact (blindAuctionAfterCall rd767 (by decide)).2 rfl

theorem blindAuctionX_auctionEnd_callInsufficientRevert {σ A I} {g : Sat256}
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨256⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndRevealEndWord σ I).toNat < (auctionEndTimestampWord I).toNat)
    (hended : auctionEndEndedWord σ I = ⟨0⟩)
    (hbalance : ¬ auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I ≤
      (auctionEndAfterEndedMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩ (·.balance)))
    (hdepth : I.depth.val < 1024) :
    RDrev fork blindAuctionBytecode g (initState σ g A I) := by
  obtain ⟨gasArg, _, _, rd766⟩ := blindAuctionX_auctionEnd_toCall
    (σ := σ) (A := A) (I := I) (g := g)
    hperm hwv hreach htime hended
  obtain ⟨_, _, rd767⟩ :=
    RD.callValueInsufficientBalance rd766 hperm
      ((Examples.BlindAuction.Bytecode.decodes_code (t := 754) rfl).drop 11 766 rfl).head
      hbalance hdepth (by evm_ov)
  exact (blindAuctionAfterCall rd767 (by decide)).2 rfl

theorem blindAuctionX_auctionEnd_afterCall_revert {σ A I} {g : Sat256}
    {acc : AccountMap} {o : ByteArray} {k C : ℕ}
    (rd : RD fork blindAuctionBytecode I g (initState σ g A I) ⟨767⟩
      [⟨0⟩, ⟨128⟩,
        auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I,
        auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I,
        ⟨0⟩, auctionEndRevealEndWord σ I, ⟨276⟩, blindAuctionSelWord I]
      (auctionEndEventMem σ I) (UInt256.ofNat 6) o acc k C)
    (hosz : o.size < UInt256.size) :
    RDrev fork blindAuctionBytecode g (initState σ g A I) := by
  exact (blindAuctionAfterCall rd hosz).2 rfl

theorem blindAuctionX_auctionEnd_afterCall_return {σ A I} {g : Sat256}
    {acc : AccountMap} {o : ByteArray} {k C : ℕ}
    (rd : RD fork blindAuctionBytecode I g (initState σ g A I) ⟨767⟩
      [⟨1⟩, ⟨128⟩,
        auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I,
        auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I,
        ⟨0⟩, auctionEndRevealEndWord σ I, ⟨276⟩, blindAuctionSelWord I]
      (auctionEndEventMem σ I) (UInt256.ofNat 6) o acc k C)
    (hosz : o.size < UInt256.size) :
    RDret fork blindAuctionBytecode g (initState σ g A I) acc ByteArray.empty := by
  exact (blindAuctionAfterCall rd hosz).1 (by decide)

theorem blindAuctionAuctionEndSelector_size {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x2a, 0x24, 0xf4, 0x6c]⟩) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x2a, 0x24, 0xf4, 0x6c]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem blindAuctionDispatch_auctionEnd {cd : ByteArray}
    (hsel : ((⟨#[0x2a, 0x24, 0xf4, 0x6c]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg blindAuctionContract cd = some auctionEndTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0x2a, 0x24, 0xf4, 0x6c]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [bidTransition, revealTransition, withdrawTransition])
    (post := [beneficiaryGetter, biddingEndGetter, revealEndGetter, endedGetter,
      highestBidderGetter, highestBidGetter, bidsGetter])
    rfl rfl ?_ (by rw [selectorOf, blindAuctionAuctionEndSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · rw [selectorOf, blindAuctionBidSelectorBytes, hcd]; decide
  · rw [selectorOf, blindAuctionRevealSelectorBytes, hcd]; decide
  · rw [selectorOf, blindAuctionWithdrawSelectorBytes, hcd]; decide

theorem blindAuctionDecode_auctionEnd {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    decodeCalldata (auctionEndTransition.params.map Param.name)
      (transitionSignature auctionEndTransition).paramTypes I.calldata = some ∅ := by
  show decodeCalldata [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

theorem blindAuctionAuctionEndBodyReverts_nonpayable {evm : EVM.State} {locals : Store}
    (h : evm.executionEnv.weiValue ≠ ⟨0⟩) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm locals
      auctionEndTransition.body .reverted := by
  dsimp [auctionEndTransition]
  exact bodyReverts_nonPayable h

/-- `auctionEnd()` body (pc 256) refines its transition. -/
theorem blindAuctionAuctionEndBodyCore {σ A I}
    {g : UInt256}
    (hcode : I.code = blindAuctionBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x2a, 0x24, 0xf4, 0x6c]⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨256⟩
      [blindAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ
      k C)
 :
    runtimeRefinementFor fork blindAuctionConfig blindAuctionContract
      σ g A I := by
  have _hsize : I.calldata.size < UInt256.size := hsize
  have hsz := blindAuctionAuctionEndSelector_size hsel
  have hd := blindAuctionDispatch_auctionEnd (cd := I.calldata) hsel
  have hdec := blindAuctionDecode_auctionEnd (I := I) hsz
  let evmE := initState σ (Sat256.ofUInt256 g) A I
  let evmS := initState σ (Sat256.ofUInt256 g) A I
  by_cases hwv : I.weiValue = ⟨0⟩
  · by_cases htimeBad :
        (auctionEndTimestampWord I).toNat ≤ (auctionEndRevealEndWord σ I).toNat
    · have htimeS :
          (auctionEndTimestampWord I).toNat ≤ (auctionEndRevealEndWord σ I).toNat := by
        exact htimeBad
      have hbody :
          ExecTransitionBody fork blindAuctionConfig blindAuctionContract evmS ∅
            auctionEndTransition.body .reverted :=
        blindAuctionAuctionEndBodyReverts_time evmS
          (by simpa [evmS, initState] using hwv)
          (by
            simpa [evmS, initState, auctionEndRevealEndWord, auctionEndTimestampWord,
              Stele.EVM.storageLoad, State.lookupAccount] using! htimeS)
      exact (blindAuctionX_auctionEnd_timeRevert (g := Sat256.ofUInt256 g) hwv hreach
          htimeBad)
        |>.reEquivExecutionRevert hcode hd hdec hbody
    · have htimeLt :
          (auctionEndRevealEndWord σ I).toNat < (auctionEndTimestampWord I).toNat := by
        omega
      have htimeS :
          (auctionEndRevealEndWord σ I).toNat < (auctionEndTimestampWord I).toNat := by
        exact htimeLt
      by_cases hendedZero : auctionEndEndedWord σ I = ⟨0⟩
      · have hendedSZero : auctionEndEndedWord σ I = ⟨0⟩ := by
          exact hendedZero
        have hendedSState : auctionEndEndedWordState evmS = ⟨0⟩ := by
          simpa [evmS, initState, auctionEndEndedWordState, auctionEndEndedRawWordState,
            auctionEndEndedWord, Stele.EVM.storageLoad, State.lookupAccount] using! hendedSZero
        let evmEAfter := auctionEndAfterEndedState evmE
        let evmSAfter := auctionEndAfterEndedState evmS
        have hAfterState : evmEAfter = evmSAfter := rfl
        by_cases hperm : I.perm = true
        swap
        · have hpf : I.perm = false := by simpa using hperm
          exact (blindAuctionX_auctionEnd_static
              (g := Sat256.ofUInt256 g) hpf hwv hreach htimeLt hendedZero).reEquivStaticHalt
            hcode hd hdec
            (blindAuctionAuctionEndBodyStatic evmS
              (by simpa [evmS, initState] using hwv)
              (by
                simpa [evmS, initState, auctionEndRevealEndWord, auctionEndTimestampWord,
                  Stele.EVM.storageLoad, State.lookupAccount] using! htimeS)
              hendedSState (by simpa [evmS, initState] using hpf))
        by_cases hdepthEq : I.depth = 1024
        · let evmSFail : EVM.State :=
            { evmSAfter with
              substate := (Ethereum.EVM.callSubstate fork
                evmSAfter.accountMap (EVM.address
                  (AccountAddress.ofNat (auctionEndBeneficiaryWordState evmSAfter).toNat))
                    evmSAfter.substate) }
          have hcall :
              callViaEVM fork evmSAfter
                (EVM.address
                  (AccountAddress.ofNat (auctionEndBeneficiaryWordState evmSAfter).toNat))
                (Int.ofNat (auctionEndHighestBidWordState evmSAfter).toNat)
                ByteArray.empty (false, evmSFail, ByteArray.empty) := by
            apply callViaEVM.callNotMade
            · rfl
            · rfl
            · rintro ⟨_, hdepthNe⟩
              exact hdepthNe (by
                simpa [evmSAfter, evmS, initState, auctionEndAfterEndedState_executionEnv]
                  using hdepthEq)
          have hbody :
              ExecTransitionBody fork blindAuctionConfig blindAuctionContract evmS ∅
                auctionEndTransition.body .reverted :=
            blindAuctionAuctionEndBodyReverts_callFailure (hperm := by assumption) evmS evmSFail ByteArray.empty
              (by simpa [evmS, initState] using hwv)
              (by
                simpa [evmS, initState, auctionEndRevealEndWord, auctionEndTimestampWord,
                  Stele.EVM.storageLoad, State.lookupAccount] using! htimeS)
              hendedSState
              (by simpa [evmSAfter] using hcall)
          exact (blindAuctionX_auctionEnd_callDepthRevert (g := Sat256.ofUInt256 g) hperm
              hwv hreach htimeLt hendedZero hdepthEq)
            |>.reEquivExecutionRevert hcode hd hdec hbody
        · have hdepthLt : I.depth.val < 1024 := by
            have hle : I.depth.val ≤ 1024 := Nat.le_of_lt_succ I.depth.isLt
            have hneVal : I.depth.val ≠ 1024 := by
              intro hv
              apply hdepthEq
              exact Fin.ext hv
            omega
          by_cases hbalance : (
                auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I ≤
                  ((auctionEndAfterEndedMap σ I).get? I.codeOwner).elim ⟨0⟩
                    (fun x => x.balance))
          · obtain ⟨σ', z, out, A_in, callGas, kCall, CCall, hTheta, rd767⟩ :=
              blindAuctionX_auctionEnd_callMade (g := Sat256.ofUInt256 g) hperm hwv
                hreach htimeLt hendedZero hbalance hdepthLt
            obtain ⟨g'', A', hThetaEq⟩ := hTheta
            let targetE : EVM.Address :=
              AccountAddress.ofUInt256 (auctionEndBeneficiaryWord
                evmEAfter.accountMap evmEAfter.executionEnv)
            let valueE : ℤ :=
              Int.ofNat (auctionEndHighestBidWord evmEAfter.accountMap evmEAfter.executionEnv).toNat
            let evmECall : EVM.State :=
              { evmEAfter with accountMap := σ', substate := A' }
            have hBenefE :
                auctionEndBeneficiaryWordState evmEAfter =
                  auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I := by
              simpa [evmEAfter, evmE] using
                (auctionEndBeneficiaryWordState_afterEnded_init
                  (σ := σ) (A := A)
                  (I := I) (g := Sat256.ofUInt256 g))
            have hBenefES :
                auctionEndBeneficiaryWordState evmEAfter =
                  auctionEndBeneficiaryWordState evmSAfter := by
              unfold auctionEndBeneficiaryWordState auctionEndBeneficiaryRawWordState
              rw [hAfterState]
            have hHighE :
                auctionEndHighestBidWordState evmEAfter =
                  auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I := by
              simpa [evmEAfter, evmE] using
                (auctionEndHighestBidWordState_afterEnded_init
                  (σ := σ) (A := A)
                  (I := I) (g := Sat256.ofUInt256 g))
            have hHighES :
                auctionEndHighestBidWordState evmEAfter =
                  auctionEndHighestBidWordState evmSAfter := by
              unfold auctionEndHighestBidWordState
              rw [hAfterState]
            have hAfterMapE :
                evmEAfter.accountMap = auctionEndAfterEndedMap σ I := by
              simpa [evmEAfter, evmE] using
                (auctionEndAfterEndedState_accountMap_init
                  (σ := σ) (A := A)
                  (I := I) (g := Sat256.ofUInt256 g))
            have hAfterEnvE : evmEAfter.executionEnv = I := by
              simpa [evmEAfter, evmE] using!
                (auctionEndAfterEndedState_executionEnv
                  (initState σ (Sat256.ofUInt256 g) A I))
            have hBalE :
                (auctionEndAfterEndedMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩
                    (·.balance)) =
                  (evmEAfter.accountMap.get? evmEAfter.executionEnv.codeOwner |>.elim
                    ⟨0⟩ (·.balance)) := by
              simpa [evmEAfter, evmE] using
                (auctionEndAfterEndedState_balance_init
                  (σ := σ) (A := A) (I := I)
                  (g := Sat256.ofUInt256 g))
            have hcallE :
                callViaEVM fork evmEAfter targetE valueE ByteArray.empty (z, evmECall, out) := by
              refine callViaEVM.callMade
                (valueWord := auctionEndHighestBidWord evmEAfter.accountMap evmEAfter.executionEnv)
                (σ' := σ') (g' := g'') (A' := A')
                ?_ ?_ ?_ ?_ ?_
              · exact (wordOfInt_ofNat_toNat
                  (auctionEndHighestBidWord evmEAfter.accountMap evmEAfter.executionEnv)).symm
              · refine ⟨callGas, A_in, ?_⟩
                rw [hAfterEnvE, hAfterMapE]
                simpa [targetE, hperm, accountAddress_roundtrip, hAfterMapE, hAfterEnvE,
                  initState] using hThetaEq
              · simp [evmECall]
              · simpa [hAfterMapE, hAfterEnvE, hBalE] using hbalance
              · intro hd
                exact hdepthEq (by
                  simpa [evmEAfter, evmE, initState, auctionEndAfterEndedState_executionEnv] using hd)
            have houtsz : out.size < UInt256.size := by
              have hsizeΘ := Theta_returnData_size_lt (fork := fork)
                (auctionEndAfterEndedMap σ I) A_in
                (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner))
                (AccountAddress.ofUInt256 (auctionEndBeneficiaryWord
                  (auctionEndAfterEndedMap σ I) I))
                (toExecute fork (auctionEndAfterEndedMap σ I)
                  (AccountAddress.ofUInt256 (auctionEndBeneficiaryWord
                    (auctionEndAfterEndedMap σ I) I)))
                callGas
                (auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I)
                (auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I)
                ByteArray.empty (I.depth + 1) I.block I.tx I.perm
                (by simp [UInt256.size])
              rw [← hThetaEq] at hsizeΘ
              exact hsizeΘ
            have hBenefTarget :
                auctionEndBeneficiaryWord evmEAfter.accountMap evmEAfter.executionEnv =
                  auctionEndBeneficiaryWordState evmSAfter := by
              rw [hAfterMapE, hAfterEnvE, ← hBenefE, hBenefES]
            have hTargetEq :
                targetE =
                  EVM.address
                    (AccountAddress.ofNat (auctionEndBeneficiaryWordState evmSAfter).toNat) := by
              calc
                targetE =
                    AccountAddress.ofUInt256 (auctionEndBeneficiaryWordState evmSAfter) := by
                  simp [targetE, hBenefTarget]
                _ = AccountAddress.ofNat (auctionEndBeneficiaryWordState evmSAfter).toNat := by
                  simpa [auctionEndBeneficiaryWordState] using
                    (accountAddress_masked_ofNat_toNat
                      (auctionEndBeneficiaryRawWordState evmSAfter)).symm
                _ = EVM.address
                    (AccountAddress.ofNat (auctionEndBeneficiaryWordState evmSAfter).toNat) := by
                  exact (evm_address_of_address_toNat
                    (AccountAddress.ofNat (auctionEndBeneficiaryWordState evmSAfter).toNat)).symm
            have hValueTarget :
                auctionEndHighestBidWord evmEAfter.accountMap evmEAfter.executionEnv =
                  auctionEndHighestBidWordState evmSAfter := by
              rw [hAfterMapE, hAfterEnvE, ← hHighE, hHighES]
            have hValueEq :
                valueE = Int.ofNat (auctionEndHighestBidWordState evmSAfter).toNat := by
              simp [valueE, hValueTarget]
            let evmSCall : EVM.State := evmECall
            have hcallS :
                callViaEVM fork evmSAfter
                  (EVM.address
                    (AccountAddress.ofNat (auctionEndBeneficiaryWordState evmSAfter).toNat))
                  (Int.ofNat (auctionEndHighestBidWordState evmSAfter).toNat)
                  ByteArray.empty (z, evmSCall, out) := by
              simpa [evmSCall, evmECall, evmEAfter, evmSAfter, evmE, evmS,
                targetE, valueE, hTargetEq, hValueEq] using! hcallE
            cases z
            · have hbody :
                  ExecTransitionBody fork blindAuctionConfig blindAuctionContract evmS ∅
                    auctionEndTransition.body .reverted :=
                blindAuctionAuctionEndBodyReverts_callFailure (hperm := by assumption) evmS evmSCall out
                  (by simpa [evmS, initState] using hwv)
                  (by
                    simpa [evmS, initState, auctionEndRevealEndWord, auctionEndTimestampWord,
                      Stele.EVM.storageLoad, State.lookupAccount] using! htimeS)
                  hendedSState
                  (by simpa [evmSAfter] using hcallS)
              have hrev : RDrev fork blindAuctionBytecode (Sat256.ofUInt256 g)
                  (initState σ (Sat256.ofUInt256 g) A I) :=
                blindAuctionX_auctionEnd_afterCall_revert
                  (σ := σ) (A := A) (I := I)
                  (g := Sat256.ofUInt256 g)
                  (rd := by simpa using rd767) houtsz
              exact hrev.reEquivExecutionRevert hcode hd hdec hbody
            · have hbody :
                  ExecTransitionBody fork blindAuctionConfig blindAuctionContract evmS ∅
                    auctionEndTransition.body
                    (.returned { contract := blindAuctionContract, locals := auctionEndCallStore true out }
                      evmSCall none) :=
                blindAuctionAuctionEndBodyReturns_callSuccess (hperm := by assumption) evmS evmSCall out
                  (by simpa [evmS, initState] using hwv)
                  (by
                    simpa [evmS, initState, auctionEndRevealEndWord, auctionEndTimestampWord,
                      Stele.EVM.storageLoad, State.lookupAccount] using! htimeS)
                  hendedSState
                  (by simpa [evmSAfter] using hcallS)
              have hret : RDret fork blindAuctionBytecode (Sat256.ofUInt256 g)
                  (initState σ (Sat256.ofUInt256 g) A I)
                  σ' ByteArray.empty :=
                blindAuctionX_auctionEnd_afterCall_return
                  (σ := σ) (A := A) (I := I)
                  (g := Sat256.ofUInt256 g)
                  (rd := by simpa using rd767) houtsz
              exact hret.reEquivExecutionGen
                (hcode := hcode) (hd := hd) (hdec := hdec) (hbody := hbody)
                (hAccounts := rfl)
                (henc := returnEquiv.fallthrough rfl rfl (by
                  simp [auctionEndTransition, encodeReturnValues?, encodeABIValues?,
                    encodeABIValuesFrom?, abiTupleHeadSize?]; rfl))
          · let evmSFail : EVM.State :=
              { evmSAfter with
                substate := (Ethereum.EVM.callSubstate fork
                  evmSAfter.accountMap (EVM.address
                    (AccountAddress.ofNat (auctionEndBeneficiaryWordState evmSAfter).toNat))
                      evmSAfter.substate) }
            have hHighE :
                auctionEndHighestBidWordState evmEAfter =
                  auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I := by
              simpa [evmEAfter, evmE] using
                (auctionEndHighestBidWordState_afterEnded_init
                  (σ := σ) (A := A)
                  (I := I) (g := Sat256.ofUInt256 g))
            have hHighES :
                auctionEndHighestBidWordState evmEAfter =
                  auctionEndHighestBidWordState evmSAfter := by
              unfold auctionEndHighestBidWordState
              rw [hAfterState]
            have hBalE :
                ((auctionEndAfterEndedMap σ I).get? I.codeOwner).elim ⟨0⟩
                    (fun x => x.balance) =
                  (evmEAfter.accountMap.get? evmEAfter.executionEnv.codeOwner |>.elim
                    ⟨0⟩ (·.balance)) := by
              simpa [evmEAfter, evmE] using
                (auctionEndAfterEndedState_balance_init
                  (σ := σ) (A := A) (I := I)
                  (g := Sat256.ofUInt256 g))
            have hBalES :
                (evmEAfter.accountMap.get? evmEAfter.executionEnv.codeOwner |>.elim
                    ⟨0⟩ (·.balance)) =
                  (evmSAfter.accountMap.get? evmSAfter.executionEnv.codeOwner |>.elim
                    ⟨0⟩ (·.balance)) :=
              by rw [hAfterState]
            have hcall :
                callViaEVM fork evmSAfter
                  (EVM.address
                    (AccountAddress.ofNat (auctionEndBeneficiaryWordState evmSAfter).toNat))
                  (Int.ofNat (auctionEndHighestBidWordState evmSAfter).toNat)
                  ByteArray.empty (false, evmSFail, ByteArray.empty) := by
              apply callViaEVM.callNotMade
              · rfl
              · rfl
              · rintro ⟨hvalueBal, _⟩
                have hvalueBal' :
                    auctionEndHighestBidWordState evmSAfter ≤
                      (evmSAfter.accountMap.get? evmSAfter.executionEnv.codeOwner |>.elim
                        ⟨0⟩ (·.balance)) := by
                  rw [wordOfInt_ofNat_toNat] at hvalueBal
                  exact hvalueBal
                have hvalueBalE :
                    auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I ≤
                      (evmEAfter.accountMap.get? evmEAfter.executionEnv.codeOwner |>.elim
                        ⟨0⟩ (·.balance)) := by
                  simpa [← hHighES, hHighE, ← hBalES] using hvalueBal'
                exact hbalance (by simpa only [hBalE] using hvalueBalE)
            have hbody :
                ExecTransitionBody fork blindAuctionConfig blindAuctionContract evmS ∅
                  auctionEndTransition.body .reverted :=
              blindAuctionAuctionEndBodyReverts_callFailure (hperm := by assumption) evmS evmSFail ByteArray.empty
                (by simpa [evmS, initState] using hwv)
                (by
                  simpa [evmS, initState, auctionEndRevealEndWord, auctionEndTimestampWord,
                    Stele.EVM.storageLoad, State.lookupAccount] using! htimeS)
                hendedSState
                (by simpa [evmSAfter] using hcall)
            exact (blindAuctionX_auctionEnd_callInsufficientRevert (g := Sat256.ofUInt256 g)
                hperm hwv hreach htimeLt hendedZero hbalance hdepthLt)
              |>.reEquivExecutionRevert hcode hd hdec hbody
      · have hendedBad : auctionEndEndedWord σ I ≠ ⟨0⟩ := hendedZero
        have hendedS : auctionEndEndedWord σ I ≠ ⟨0⟩ := by
          intro hz
          exact hendedBad hz
        have hbody :
            ExecTransitionBody fork blindAuctionConfig blindAuctionContract evmS ∅
              auctionEndTransition.body .reverted :=
          blindAuctionAuctionEndBodyReverts_ended evmS
            (by simpa [evmS, initState] using hwv)
            (by
              simpa [evmS, initState, auctionEndRevealEndWord, auctionEndTimestampWord,
                Stele.EVM.storageLoad, State.lookupAccount] using! htimeS)
            (by
              simpa [evmS, initState, auctionEndEndedWordState, auctionEndEndedRawWordState,
                auctionEndEndedWord, Stele.EVM.storageLoad, State.lookupAccount] using! hendedS)
        exact (blindAuctionX_auctionEnd_endedRevert (g := Sat256.ofUInt256 g) hwv hreach
            htimeLt hendedBad)
          |>.reEquivExecutionRevert hcode hd hdec hbody
  · have hbody :
        ExecTransitionBody fork blindAuctionConfig blindAuctionContract
          (initState σ (Sat256.ofUInt256 g) A I) ∅
          auctionEndTransition.body .reverted := by
      exact blindAuctionAuctionEndBodyReverts_nonpayable (by simpa [initState] using hwv)
    exact (blindAuctionX_auctionEnd_nonpayable (g := Sat256.ofUInt256 g) hwv hreach)
      |>.reEquivExecutionRevert hcode hd hdec hbody

end BlindAuction
