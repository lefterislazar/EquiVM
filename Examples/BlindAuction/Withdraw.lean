import Examples.BlindAuction.Storage
import Examples.BlindAuction.RuntimeSegments
import Examples.SimpleAuction.Withdraw
import Reasoning.ExternalCall
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace BlindAuction

/-! ## `withdraw()` outer body facts -/

abbrev withdrawSourceWord (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat I.source.val

def withdrawSenderKey (I : ExecutionEnv) : KeyValue :=
  .address I.source

def withdrawAmountSlot (I : ExecutionEnv) : UInt256 :=
  pendingReturnsSlot (withdrawSenderKey I)

def withdrawAmountWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD (withdrawAmountSlot I) ⟨0⟩)

def withdrawZeroMap (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner σ (withdrawAmountSlot I) ⟨0⟩

def withdrawClearedState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner (withdrawAmountSlot I) ⟨0⟩

def withdrawZeroState (evm : EVM.State) : EVM.State :=
  withdrawClearedState evm evm.executionEnv

def withdrawAmountStore (amount : UInt256) : Store :=
  (∅ : Store).insert "amount" (.int (Int.ofNat amount.toNat))

def withdrawCallStore (amount : UInt256) (success : Bool) (out : ByteArray) : Store :=
  ((withdrawAmountStore amount).insert "success" (.bool success)).insert "_data" (.bytes out)

def withdrawKeyMem (I : ExecutionEnv) : ByteArray :=
  (UInt256.toByteArray (withdrawSourceWord I)).write 0 solcFreePtrMem 0 32

def withdrawLoadHashMem (I : ExecutionEnv) : ByteArray :=
  (UInt256.toByteArray (⟨7⟩ : UInt256)).write 0 (withdrawKeyMem I) 32 32

def withdrawRehashKeyMem (I : ExecutionEnv) : ByteArray :=
  (UInt256.toByteArray (withdrawSourceWord I)).write 0 (withdrawLoadHashMem I) 0 32

def withdrawRehashMem (I : ExecutionEnv) : ByteArray :=
  (UInt256.toByteArray (⟨7⟩ : UInt256)).write 0 (withdrawRehashKeyMem I) 32 32

theorem withdrawAmountSlot_spec (I : ExecutionEnv) :
    withdrawAmountSlot I = blindAuctionMappingSlot (withdrawSourceWord I) ⟨7⟩ := by
  unfold withdrawAmountSlot pendingReturnsSlot blindAuctionMappingSlot withdrawSenderKey
  rw [show keyValueToWord (.address I.source) = withdrawSourceWord I by
    simpa [withdrawSourceWord] using keyValueToWord_address I.source]

theorem withdrawKeyMem_size (I : ExecutionEnv) : (withdrawKeyMem I).size = 96 := by
  unfold withdrawKeyMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [solcFreePtrMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    ByteArray.size_extract, solcFreePtrMem_size, toByteArray_size]
  norm_num

theorem withdrawLoadHashMem_size (I : ExecutionEnv) : (withdrawLoadHashMem I).size = 96 := by
  unfold withdrawLoadHashMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [withdrawKeyMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    ByteArray.size_extract, withdrawKeyMem_size, toByteArray_size]
  norm_num

theorem withdrawRehashKeyMem_size (I : ExecutionEnv) : (withdrawRehashKeyMem I).size = 96 := by
  unfold withdrawRehashKeyMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [withdrawLoadHashMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    ByteArray.size_extract, withdrawLoadHashMem_size, toByteArray_size]
  norm_num

theorem withdrawRehashMem_size (I : ExecutionEnv) : (withdrawRehashMem I).size = 96 := by
  unfold withdrawRehashMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [withdrawRehashKeyMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    ByteArray.size_extract, withdrawRehashKeyMem_size, toByteArray_size]
  norm_num

theorem withdrawKeyMem_read0 (I : ExecutionEnv) :
    (withdrawKeyMem I).readWithPadding 0 32 =
      UInt256.toByteArray (withdrawSourceWord I) := by
  unfold withdrawKeyMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size]) (by rw [solcFreePtrMem_size]; omega)]
  rw [show (UInt256.toByteArray (withdrawSourceWord I)).extract 0 32 =
      UInt256.toByteArray (withdrawSourceWord I) from by
        apply ByteArray.ext
        rw [ByteArray.data_extract, Array.extract_eq_self_of_le]
        show (UInt256.toByteArray (withdrawSourceWord I)).data.size ≤ 32
        rw [show (UInt256.toByteArray (withdrawSourceWord I)).data.size =
          (UInt256.toByteArray (withdrawSourceWord I)).size from rfl, toByteArray_size]]

theorem withdrawRehashKeyMem_read0 (I : ExecutionEnv) :
    (withdrawRehashKeyMem I).readWithPadding 0 32 =
      UInt256.toByteArray (withdrawSourceWord I) := by
  unfold withdrawRehashKeyMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size])
    (by rw [withdrawLoadHashMem_size]; omega)]
  rw [show (UInt256.toByteArray (withdrawSourceWord I)).extract 0 32 =
      UInt256.toByteArray (withdrawSourceWord I) from by
        apply ByteArray.ext
        rw [ByteArray.data_extract, Array.extract_eq_self_of_le]
        show (UInt256.toByteArray (withdrawSourceWord I)).data.size ≤ 32
        rw [show (UInt256.toByteArray (withdrawSourceWord I)).data.size =
          (UInt256.toByteArray (withdrawSourceWord I)).size from rfl, toByteArray_size]]

set_option maxHeartbeats 1000000 in
theorem withdrawLoadHashMem_read0_64 (I : ExecutionEnv) :
    (withdrawLoadHashMem I).readWithPadding 0 64 =
      UInt256.toByteArray (withdrawSourceWord I) ++ UInt256.toByteArray (⟨7⟩ : UInt256) := by
  rw [readWithPadding_eq_extract' _ 0 64 (by norm_num) (by norm_num)
      (by rw [withdrawLoadHashMem_size]; norm_num)]
  unfold withdrawLoadHashMem
  rw [write32_eq _ _ 32 (by rw [toByteArray_size]) (by rw [withdrawKeyMem_size]; omega)]
  let M := withdrawKeyMem I
  let S := UInt256.toByteArray (⟨7⟩ : UInt256)
  change (M.extract 0 32 ++ S.extract 0 32 ++ M.extract (32 + 32) M.size).extract
        0 (0 + 64) =
      UInt256.toByteArray (withdrawSourceWord I) ++ S
  rw [show 0 + 64 = 64 by norm_num]
  rw [byteArray_extract_two_chunks_0]
  · have hM0 : M.extract 0 32 = UInt256.toByteArray (withdrawSourceWord I) := by
      dsimp [M]
      rw [← readWithPadding_eq_extract (withdrawKeyMem I) 0
        (by rw [withdrawKeyMem_size]; omega)]
      exact withdrawKeyMem_read0 I
    have hSself : S.extract 0 32 = S := by
      dsimp [S]
      rw [show 32 = (UInt256.toByteArray (⟨7⟩ : UInt256)).size by rw [toByteArray_size]]
      exact byteArray_extract_self _
    rw [hM0, hSself]
  · rw [ByteArray.size_extract]
    dsimp [M]
    rw [withdrawKeyMem_size]
    norm_num
  · rw [ByteArray.size_extract]
    dsimp [S]
    rw [toByteArray_size]
    norm_num

set_option maxHeartbeats 1000000 in
theorem withdrawRehashMem_read0_64 (I : ExecutionEnv) :
    (withdrawRehashMem I).readWithPadding 0 64 =
      UInt256.toByteArray (withdrawSourceWord I) ++ UInt256.toByteArray (⟨7⟩ : UInt256) := by
  rw [readWithPadding_eq_extract' _ 0 64 (by norm_num) (by norm_num)
      (by rw [withdrawRehashMem_size]; norm_num)]
  unfold withdrawRehashMem
  rw [write32_eq _ _ 32 (by rw [toByteArray_size])
    (by rw [withdrawRehashKeyMem_size]; omega)]
  let M := withdrawRehashKeyMem I
  let S := UInt256.toByteArray (⟨7⟩ : UInt256)
  change (M.extract 0 32 ++ S.extract 0 32 ++ M.extract (32 + 32) M.size).extract
        0 (0 + 64) =
      UInt256.toByteArray (withdrawSourceWord I) ++ S
  rw [show 0 + 64 = 64 by norm_num]
  rw [byteArray_extract_two_chunks_0]
  · have hM0 : M.extract 0 32 = UInt256.toByteArray (withdrawSourceWord I) := by
      dsimp [M]
      rw [← readWithPadding_eq_extract (withdrawRehashKeyMem I) 0
        (by rw [withdrawRehashKeyMem_size]; omega)]
      exact withdrawRehashKeyMem_read0 I
    have hSself : S.extract 0 32 = S := by
      dsimp [S]
      rw [show 32 = (UInt256.toByteArray (⟨7⟩ : UInt256)).size by rw [toByteArray_size]]
      exact byteArray_extract_self _
    rw [hM0, hSself]
  · rw [ByteArray.size_extract]
    dsimp [M]
    rw [withdrawRehashKeyMem_size]
    norm_num
  · rw [ByteArray.size_extract]
    dsimp [S]
    rw [toByteArray_size]
    norm_num

theorem withdrawLoadHashMem_read64 (I : ExecutionEnv) :
    (withdrawLoadHashMem I).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold withdrawLoadHashMem
  rw [write32_read_above _ _ 32 64 (by rw [toByteArray_size])
    (by rw [withdrawKeyMem_size]; omega)
    (by omega)
    (by rw [withdrawKeyMem_size])]
  unfold withdrawKeyMem
  rw [write32_read_above _ _ 0 64 (by rw [toByteArray_size])
    (by rw [solcFreePtrMem_size]; omega)
    (by omega)
    (by rw [solcFreePtrMem_size])]
  exact solcFreePtrMem_read64

theorem withdrawRehashMem_read64 (I : ExecutionEnv) :
    (withdrawRehashMem I).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold withdrawRehashMem
  rw [write32_read_above _ _ 32 64 (by rw [toByteArray_size])
    (by rw [withdrawRehashKeyMem_size]; omega)
    (by omega)
    (by rw [withdrawRehashKeyMem_size])]
  unfold withdrawRehashKeyMem
  rw [write32_read_above _ _ 0 64 (by rw [toByteArray_size])
    (by rw [withdrawLoadHashMem_size]; omega)
    (by omega)
    (by rw [withdrawLoadHashMem_size])]
  exact withdrawLoadHashMem_read64 I

theorem withdrawRehashMem_mload64 (I : ExecutionEnv) :
    (if (⟨64⟩ : UInt256).toNat ≥ (withdrawRehashMem I).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian ((withdrawRehashMem I).readWithPadding
         (⟨64⟩ : UInt256).toNat 32))) = ⟨128⟩ :=
  mloadFreePtrValue (by rw [withdrawRehashMem_size]; decide)
    (withdrawRehashMem_read64 I)

theorem withdrawLoadMappingKeccak (I : ExecutionEnv) :
    UInt256.ofNat
        (fromByteArrayBigEndian (KEC ((withdrawLoadHashMem I).readWithPadding 0 64)))
      = withdrawAmountSlot I := by
  rw [withdrawLoadHashMem_read0_64, withdrawAmountSlot_spec]
  exact mappingSlot_single (withdrawSourceWord I) ⟨7⟩

theorem withdrawRehashMappingKeccak (I : ExecutionEnv) :
    UInt256.ofNat
        (fromByteArrayBigEndian (KEC ((withdrawRehashMem I).readWithPadding 0 64)))
      = withdrawAmountSlot I := by
  rw [withdrawRehashMem_read0_64, withdrawAmountSlot_spec]
  exact mappingSlot_single (withdrawSourceWord I) ⟨7⟩

theorem withdrawStorageLocLoad_uint256 (evm : EVM.State) (slot : UInt256) :
    storageLocLoad evm (blindAuctionUint256Loc slot)
      = .int (Int.ofNat (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot).toNat) := by
  exact storageLocLoad_uint256 evm slot

theorem withdrawPendingReturns_evalStorageRef
    (evm : EVM.State) (locals : Store) :
    evalStorageRef blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      (pendingReturnsRef sender) =
    .ok { base := "pendingReturns", steps := [.mindex (withdrawSenderKey evm.executionEnv)] } := by
  simp only [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, pendingReturnsRef, sender,
    evalExpr?, envValue, valueToKey?, EvalResult.ofOption, EvalResult.bind, bind, pure,
    withdrawSenderKey]

theorem withdrawPendingReturns_storageType {I : ExecutionEnv} :
    storageTypeAt? blindAuctionContract.storage
      ({ base := "pendingReturns", steps := [.mindex (withdrawSenderKey I)] } : EvaledStorageRef) =
    some uint256St := by
  rfl

theorem withdrawPendingReturns_load (evm : EVM.State) (locals : Store)
    (hbase : locals[(pendingReturnsRef sender).base]? = none) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      (.storage (pendingReturnsRef sender)) =
    .ok (.int (Int.ofNat (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
      (withdrawAmountSlot evm.executionEnv)).toNat)) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int) (hbase := hbase)
    (her := withdrawPendingReturns_evalStorageRef evm locals)
    (hty := withdrawPendingReturns_storageType)
    (hloc := blindAuctionConfig_storage_pendingReturns (withdrawSenderKey evm.executionEnv))]
  simpa [withdrawAmountSlot] using
    withdrawStorageLocLoad_uint256 evm (withdrawAmountSlot evm.executionEnv)

theorem withdrawPendingReturns_clear (evm : EVM.State) (locals : Store)
    (hbase : locals[(pendingReturnsRef sender).base]? = none) :
    assignStorageRef? blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      .storage (pendingReturnsRef sender) (.int 0) =
    .ok ({ contract := blindAuctionContract, locals := locals },
      withdrawClearedState evm evm.executionEnv) := by
  rw [assignStorageRef_storage_scalar (hbackend := rfl) (hleaf := Or.inl ⟨_, rfl⟩) (hbase := hbase)
    (her := withdrawPendingReturns_evalStorageRef evm locals)
    (hty := withdrawPendingReturns_storageType)
    (hloc := blindAuctionConfig_storage_pendingReturns (withdrawSenderKey evm.executionEnv))
    (hstore := by
      change storageLocStore evm
          (blindAuctionUint256Loc (withdrawAmountSlot evm.executionEnv))
          (.int (Int.ofNat (⟨0⟩ : UInt256).toNat)) =
        some (withdrawClearedState evm evm.executionEnv)
      erw [storageLocStore_uint256]
      rfl)]

theorem withdrawZeroState_substate (evm : EVM.State) :
    (withdrawZeroState evm).substate = evm.substate := by
  unfold withdrawZeroState withdrawClearedState Stele.EVM.storageStore State.lookupAccount
  cases evm.accountMap.get? evm.executionEnv.codeOwner <;> simp [Option.option, State.setAccount]

theorem withdrawCallStore_success_get (amount : UInt256) (success : Bool) (out : ByteArray) :
    (withdrawCallStore amount success out)["success"]? = some (.bool success) := by
  change (withdrawCallStore amount success out).get? "success" = some (.bool success)
  unfold withdrawCallStore
  rw [store_get_ne]
  · exact store_get_self _ _ _
  · decide

theorem withdrawCallStore_amount_get (amount : UInt256) (success : Bool) (out : ByteArray) :
    (withdrawCallStore amount success out)["amount"]? =
      some (.int (Int.ofNat amount.toNat)) := by
  change (withdrawCallStore amount success out).get? "amount" =
    some (.int (Int.ofNat amount.toNat))
  unfold withdrawCallStore withdrawAmountStore
  rw [store_get_ne]
  · rw [store_get_ne]
    · exact store_get_self _ _ _
    · decide
  · decide


theorem evalExpr_withdraw_sender (evm : EVM.State) (locals : Store) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      sender = .ok (.address evm.executionEnv.source) := by
  simp [sender, evalExpr?, envValue, pure]

theorem evalExpr_withdraw_amount_gt_false (evm : EVM.State) (amount : UInt256)
    (hzero : amount = ⟨0⟩) :
    evalExpr? blindAuctionConfig
      { contract := blindAuctionContract, locals := withdrawAmountStore amount } evm
      (.binary .gt (.var "amount") (.intLit 0)) = .ok (.bool false) := by
  subst hzero
  simp [withdrawAmountStore, evalExpr?, EvalResult.bind, EvalResult.ofOption, bind, pure,
    evalBinaryOp?]

theorem evalExpr_withdraw_amount_gt_true (evm : EVM.State) (amount : UInt256)
    (hpos : amount ≠ ⟨0⟩) :
    evalExpr? blindAuctionConfig
      { contract := blindAuctionContract, locals := withdrawAmountStore amount } evm
      (.binary .gt (.var "amount") (.intLit 0)) = .ok (.bool true) := by
  simp [withdrawAmountStore, evalExpr?, EvalResult.bind, EvalResult.ofOption, bind, pure,
    evalBinaryOp?]
  have hnat : 0 < amount.toNat := by
    cases amount with
    | mk val =>
        cases val with
        | mk n hlt =>
            simp [UInt256.toNat] at hpos ⊢
            omega
  omega

theorem evalExpr_withdraw_success (evm : EVM.State) (amount : UInt256) (success : Bool)
    (out : ByteArray) :
    evalExpr? blindAuctionConfig
      { contract := blindAuctionContract, locals := withdrawCallStore amount success out } evm
      (.var "success") = .ok (.bool success) := by
  rw [evalExpr?]
  simp [EvalResult.ofOption, withdrawCallStore_success_get]

theorem evalExpr_withdraw_amount (evm : EVM.State) (amount : UInt256) :
    evalExpr? blindAuctionConfig
      { contract := blindAuctionContract, locals := withdrawAmountStore amount } evm
      (.var "amount") = .ok (.int (Int.ofNat amount.toNat)) := by
  rw [evalExpr?]
  simp [EvalResult.ofOption, withdrawAmountStore]

theorem evalExpr_withdraw_emptyBytes (evm : EVM.State) (locals : Store) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      (.newBytes (.intLit 0)) = .ok (.bytes ByteArray.empty) := by
  simp [evalExpr?, pure, bind, EvalResult.bind]
  rfl

theorem withdrawAssignZero (evm : EVM.State) (amount : UInt256) :
    assignStorageRef? blindAuctionConfig
      { contract := blindAuctionContract, locals := withdrawAmountStore amount } evm
      .storage (pendingReturnsRef sender) (.int 0) =
        .ok ({ contract := blindAuctionContract, locals := withdrawAmountStore amount },
          withdrawZeroState evm) := by
  have hbase : (withdrawAmountStore amount).get? "pendingReturns" = none := by
    unfold withdrawAmountStore
    rw [store_get_ne]
    · simp
    · decide
  simpa [withdrawZeroState] using withdrawPendingReturns_clear evm (withdrawAmountStore amount) hbase

theorem blindAuctionWithdrawBodyReturns_zero (evm : EVM.State) (amount : UInt256)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hamount :
      Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
          (withdrawAmountSlot evm.executionEnv) =
        amount)
    (hzero : amount = ⟨0⟩) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm ∅ withdrawTransition.body
      (.returned { contract := blindAuctionContract, locals := withdrawAmountStore amount }
        evm none) := by
  refine ExecFuncBody.execBlockOK ?_
  unfold withdrawTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  have hamountEval :
      evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ } evm
        (.storage (pendingReturnsRef sender)) =
          .ok (.int (Int.ofNat amount.toNat)) := by
    simpa [hamount] using withdrawPendingReturns_load evm ∅ (by simp)
  refine ExecBlock.consNormal (ExecStmt.letDecl hamountEval) ?_
  refine ExecBlock.consNormal
    (ExecStmt.iteFalse
      (evalExpr_withdraw_amount_gt_false evm amount hzero)
      ExecBlock.nil) ?_
  exact ExecBlock.nil

theorem blindAuctionWithdrawBodyReturns_callSuccess
    (evm evm' : EVM.State) (amount : UInt256) (out : ByteArray)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hamount :
      Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
          (withdrawAmountSlot evm.executionEnv) =
        amount)
    (hpos : amount ≠ ⟨0⟩)
    (hcall :
      callViaEVM fork (withdrawZeroState evm) (EVM.address (withdrawZeroState evm).executionEnv.source)
        (Int.ofNat amount.toNat) ByteArray.empty (true, evm', out))
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm ∅ withdrawTransition.body
      (.returned { contract := blindAuctionContract, locals := withdrawCallStore amount true out }
        evm' none) := by
  refine ExecFuncBody.execBlockOK ?_
  unfold withdrawTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  have hamountEval :
      evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ } evm
        (.storage (pendingReturnsRef sender)) =
          .ok (.int (Int.ofNat amount.toNat)) := by
    simpa [hamount] using withdrawPendingReturns_load evm ∅ (by simp)
  refine ExecBlock.consNormal (ExecStmt.letDecl hamountEval) ?_
  refine ExecBlock.consNormal
    (ExecStmt.iteTrue
      (result := .ok
        { contract := blindAuctionContract, locals := withdrawCallStore amount true out } evm')
      (evalExpr_withdraw_amount_gt_true evm amount hpos) ?_) ?_
  · show ExecBlock fork blindAuctionConfig
      { contract := blindAuctionContract, locals := withdrawAmountStore amount } evm
      [ .assign .storage (pendingReturnsRef sender) (.intLit 0),
        .lowLevelCall sender (.var "amount") (.newBytes (.intLit 0)) "success" "_data",
        .require (.var "success") ]
      (.ok { contract := blindAuctionContract, locals := withdrawCallStore amount true out } evm')
    refine ExecBlock.consNormal
      (ExecStmt.assign
        (hperm := Or.inr hperm)
        (by simp [evalExpr?, pure]) (withdrawAssignZero evm amount)) ?_
    refine ExecBlock.consNormal
      (ExecStmt.lowLevelCallSuccess
        (hperm := Or.inr (by simpa [withdrawZeroState, withdrawClearedState] using hperm))
        (evalExpr_withdraw_sender (withdrawZeroState evm) (withdrawAmountStore amount))
        (evalExpr_withdraw_amount (withdrawZeroState evm) amount)
        (evalExpr_withdraw_emptyBytes (withdrawZeroState evm) (withdrawAmountStore amount))
        hcall) ?_
    refine ExecBlock.consNormal
      (ExecStmt.requireTrue (evalExpr_withdraw_success evm' amount true out)) ?_
    exact ExecBlock.nil
  · exact ExecBlock.nil

theorem blindAuctionWithdrawBodyReverts_callFailure
    (evm evm' : EVM.State) (amount : UInt256) (out : ByteArray)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hamount :
      Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
          (withdrawAmountSlot evm.executionEnv) =
        amount)
    (hpos : amount ≠ ⟨0⟩)
    (hcall :
      callViaEVM fork (withdrawZeroState evm) (EVM.address (withdrawZeroState evm).executionEnv.source)
        (Int.ofNat amount.toNat) ByteArray.empty (false, evm', out))
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm ∅
      withdrawTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  unfold withdrawTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  have hamountEval :
      evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ } evm
        (.storage (pendingReturnsRef sender)) =
          .ok (.int (Int.ofNat amount.toNat)) := by
    simpa [hamount] using withdrawPendingReturns_load evm ∅ (by simp)
  refine ExecBlock.consNormal (ExecStmt.letDecl hamountEval) ?_
  refine ExecBlock.consRevert
    (ExecStmt.iteTrue (result := .reverted)
      (evalExpr_withdraw_amount_gt_true evm amount hpos) ?_)
  show ExecBlock fork blindAuctionConfig
    { contract := blindAuctionContract, locals := withdrawAmountStore amount } evm
    [ .assign .storage (pendingReturnsRef sender) (.intLit 0),
      .lowLevelCall sender (.var "amount") (.newBytes (.intLit 0)) "success" "_data",
      .require (.var "success") ]
    .reverted
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr hperm)
      (by simp [evalExpr?, pure]) (withdrawAssignZero evm amount)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.lowLevelCallFailure
      (hperm := Or.inr (by simpa [withdrawZeroState, withdrawClearedState] using hperm))
      (evalExpr_withdraw_sender (withdrawZeroState evm) (withdrawAmountStore amount))
      (evalExpr_withdraw_amount (withdrawZeroState evm) amount)
      (evalExpr_withdraw_emptyBytes (withdrawZeroState evm) (withdrawAmountStore amount))
      hcall) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (evalExpr_withdraw_success evm' amount false out))

theorem blindAuctionWithdrawBodyStatic
    (evm : EVM.State) (amount : UInt256)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hamount :
      Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
          (withdrawAmountSlot evm.executionEnv) =
        amount)
    (hpos : amount ≠ ⟨0⟩)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm ∅
      withdrawTransition.body .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  unfold withdrawTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  have hamountEval :
      evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ } evm
        (.storage (pendingReturnsRef sender)) =
          .ok (.int (Int.ofNat amount.toNat)) := by
    simpa [hamount] using withdrawPendingReturns_load evm ∅ (by simp)
  refine ExecBlock.consNormal (ExecStmt.letDecl hamountEval) ?_
  refine ExecBlock.consStatic
    (ExecStmt.iteTrue (result := .staticViolation)
      (evalExpr_withdraw_amount_gt_true evm amount hpos) ?_)
  show ExecBlock fork blindAuctionConfig
    { contract := blindAuctionContract, locals := withdrawAmountStore amount } evm
    [ .assign .storage (pendingReturnsRef sender) (.intLit 0),
      .lowLevelCall sender (.var "amount") (.newBytes (.intLit 0)) "success" "_data",
      .require (.var "success") ]
    .staticViolation
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (by simp [evalExpr?, pure]) (withdrawAssignZero evm amount) hperm)

theorem blindAuctionWithdrawSelector_size {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x3c, 0xcf, 0xd6, 0x0b]⟩) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x3c, 0xcf, 0xd6, 0x0b]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem blindAuctionDispatch_withdraw {cd : ByteArray}
    (hsel : ((⟨#[0x3c, 0xcf, 0xd6, 0x0b]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg blindAuctionContract cd = some withdrawTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0x3c, 0xcf, 0xd6, 0x0b]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [bidTransition, revealTransition])
    (post := [auctionEndTransition, beneficiaryGetter, biddingEndGetter, revealEndGetter,
      endedGetter, highestBidderGetter, highestBidGetter, bidsGetter])
    rfl rfl ?_ (by rw [selectorOf, blindAuctionWithdrawSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · rw [selectorOf, blindAuctionBidSelectorBytes, hcd]; decide
  · rw [selectorOf, blindAuctionRevealSelectorBytes, hcd]; decide

theorem blindAuctionDecode_withdraw {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    decodeCalldata (withdrawTransition.params.map Param.name)
      (transitionSignature withdrawTransition).paramTypes I.calldata = some ∅ := by
  show decodeCalldata [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

open blindAuctionBlocks in
theorem blindAuctionX_withdraw_nonpayable {σ A I} {g : Sat256}
    (hwv : I.weiValue ≠ ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨332⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork blindAuctionBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  exact blindAuction_block_340 (by rd_stack)
    (blindAuction_block_332_fallthrough (by rd_stack) (isZero_eq_zero_of_ne hwv) r0)

open blindAuctionBlocks in
theorem blindAuctionX_withdraw_entry {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨332⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨834⟩ [⟨276⟩, blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, r0⟩ := hreach
  exact ⟨_, _, blindAuction_block_343 (by rd_stack)
    (blindAuction_block_332_taken (by rd_stack) (by rw [hwv]; decide) r0)⟩

/-- `pendingReturns[msg.sender]` as loaded at pc 834 (key at 0, slot 7 at 32 over the free
    pointer memory). -/
theorem withdrawLoadKeccak (I : ExecutionEnv) :
    keccakWord ⟨0⟩ (UInt256.ofNat 64) ((UInt256.ofNat 7).toByteArray.write 0
      ((UInt256.ofNat I.source.val).toByteArray.write 0 solcFreePtrMem (⟨0⟩ : UInt256).toNat 32)
      (UInt256.ofNat 32).toNat 32) = withdrawAmountSlot I :=
  withdrawLoadMappingKeccak I

theorem withdrawLoadAmount (σ : AccountMap) (I : ExecutionEnv) :
    (σ.get? I.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD
      (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 7).toByteArray.write 0
        ((UInt256.ofNat I.source.val).toByteArray.write 0 solcFreePtrMem (⟨0⟩ : UInt256).toNat 32)
        (UInt256.ofNat 32).toNat 32)) (⟨0⟩ : UInt256))) = withdrawAmountWord σ I := by
  rw [withdrawLoadKeccak]; rfl

/-- The memory after the key/slot stores at pc 856, over the one of pc 834. -/
theorem withdrawRehashMem_eq (I : ExecutionEnv) :
    (UInt256.ofNat 7).toByteArray.write 0 ((UInt256.ofNat I.source.val).toByteArray.write 0
      ((UInt256.ofNat 7).toByteArray.write 0
        ((UInt256.ofNat I.source.val).toByteArray.write 0 solcFreePtrMem (⟨0⟩ : UInt256).toNat 32)
        (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32 =
      withdrawRehashMem I := rfl

open blindAuctionBlocks in
theorem blindAuctionX_withdraw_zero {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨332⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hzero : withdrawAmountWord σ I = ⟨0⟩) :
    RDret fork blindAuctionBytecode g (initState σ g A I) σ
      ByteArray.empty := by
  obtain ⟨_, _, r0⟩ := blindAuctionX_withdraw_entry (σ := σ) (A := A) (I := I) (g := g) hwv hreach
  obtain ⟨_, _, r1⟩ := blindAuction_block_834_taken (by rd_stack)
    (by rw [withdrawLoadAmount, hzero]; decide) r0
  exact blindAuction_block_276 (by rd_stack)
    (blindAuction_block_884 (by rd_stack) (by jump_dest) r1)

set_option maxHeartbeats 1000000 in
open blindAuctionBlocks in
theorem blindAuctionX_withdraw_toCall {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨332⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hpos : withdrawAmountWord σ I ≠ ⟨0⟩) :
    (I.perm = true ∧
    ∃ gasArg k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨766⟩
      [gasArg, withdrawSourceWord I, withdrawAmountWord σ I,
        ⟨128⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, ⟨128⟩,
        withdrawAmountWord σ I, withdrawSourceWord I, ⟨0⟩,
        withdrawAmountWord σ I, ⟨276⟩, blindAuctionSelWord I]
      (withdrawRehashMem I) (UInt256.ofNat 3) ByteArray.empty
      (withdrawZeroMap σ I) k C) ∨
      (I.perm = false ∧ RDstatic fork blindAuctionBytecode g (initState σ g A I)) := by
  obtain ⟨_, _, r0⟩ := blindAuctionX_withdraw_entry (σ := σ) (A := A) (I := I) (g := g) hwv hreach
  obtain ⟨_, _, r1⟩ := blindAuction_block_834_fallthrough (by rd_stack)
    (by rw [withdrawLoadAmount]; exact isZero_eq_zero_of_ne hpos) r0
  simp only [rd_block, withdrawLoadAmount] at r1
  by_cases hperm : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hperm
    have r2 := blindAuction_seg_856_873 (by rd_stack) r1
    exact Or.inr ⟨hpf, r2.sstoreStatic hpf
      ((Examples.BlindAuction.Bytecode.decodes_code (t := 834) rfl).drop 31 873 rfl).head
      (by rd_stack)⟩
  refine Or.inl ⟨hperm, ?_⟩
  obtain ⟨_, _, r2⟩ := blindAuction_block_856 (by rd_stack) hperm r1
  simp only [rd_block, withdrawRehashMem_eq] at r2
  have hm : memLoad (UInt256.ofNat 64) (withdrawRehashMem I) = ⟨128⟩ :=
    withdrawRehashMem_mload64 I
  erw [show keccakWord ⟨0⟩ (UInt256.ofNat 64) (withdrawRehashMem I) = withdrawAmountSlot I
    from withdrawRehashMappingKeccak I, hm] at r2
  have r3 := blindAuction_block_754 (by rd_stack) r2
  simp only [rd_block, hm] at r3
  exact ⟨_, _, _, r3.baCast rfl rfl (by decide) rfl⟩

set_option maxHeartbeats 1000000 in
theorem blindAuctionX_withdraw_callMade {σ A I} {g : Sat256}
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨332⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hpos : withdrawAmountWord σ I ≠ ⟨0⟩)
    (hbalance : withdrawAmountWord σ I ≤
      (withdrawZeroMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩ (·.balance)))
    (hdepth : I.depth.val < 1024) :
    ∃ (σ' : AccountMap)
      (z : Bool) (o : ByteArray) (A_in : Substate) (callGas : UInt256) (k C : ℕ),
      (∃ (g'' : UInt256) (A' : Substate),
        (σ', g'', A', z, o) = Ethereum.EVM.Θ fork (withdrawZeroMap σ I) A_in
          (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner))
          (AccountAddress.ofUInt256 (withdrawSourceWord I))
          (toExecute fork (withdrawZeroMap σ I) (AccountAddress.ofUInt256 (withdrawSourceWord I)))
          callGas
          (withdrawAmountWord σ I) (withdrawAmountWord σ I)
          ByteArray.empty (I.depth + 1) I.block I.tx I.perm)
      ∧ o.size < UInt256.size
      ∧ RD fork blindAuctionBytecode I g (initState σ g A I) ⟨767⟩
          [(if z then ⟨1⟩ else ⟨0⟩), ⟨128⟩,
            withdrawAmountWord σ I, withdrawSourceWord I, ⟨0⟩,
            withdrawAmountWord σ I, ⟨276⟩, blindAuctionSelWord I]
          (withdrawRehashMem I) (UInt256.ofNat 3) o σ' k C := by
  obtain ⟨gasArg, _, _, rd766⟩ := permSplit_true hperm (blindAuctionX_withdraw_toCall
    (σ := σ) (A := A) (I := I) (g := g)
    hwv hreach hpos)
  obtain ⟨σ', z, o, A_in, callGas, k', C', hΘ, rd767₀, hosz⟩ :=
    rd766.callValueMade
      ((Examples.BlindAuction.Bytecode.decodes_code (t := 754) rfl).drop 11 766 rfl).head hperm hbalance hdepth (by evm_ov)
  have hmin : (min (⟨0⟩ : UInt256) (UInt256.ofNat o.size)).toNat = 0 := by
    have hle : (⟨0⟩ : UInt256) ≤ UInt256.ofNat o.size := by
      show (0 : Nat) ≤ (UInt256.ofNat o.size).val.val
      exact Nat.zero_le _
    simp [min, hle]
  have hcd : (withdrawRehashMem I).readWithPadding (⟨128⟩ : UInt256).toNat
      (⟨0⟩ : UInt256).toNat = ByteArray.empty := by
    exact byteArray_readWithPadding_zero _ _
  have hΘ' : ∃ (g'' : UInt256) (A' : Substate),
      (σ', g'', A', z, o) = Ethereum.EVM.Θ fork (withdrawZeroMap σ I) A_in
        (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner))
        (AccountAddress.ofUInt256 (withdrawSourceWord I))
        (toExecute fork (withdrawZeroMap σ I) (AccountAddress.ofUInt256 (withdrawSourceWord I)))
        callGas
        (withdrawAmountWord σ I) (withdrawAmountWord σ I)
        ByteArray.empty (I.depth + 1) I.block I.tx I.perm := by
    rcases hΘ with ⟨g'', A', hΘeq⟩
    refine ⟨g'', A', ?_⟩
    rw [hcd] at hΘeq
    exact hΘeq
  have haw : UInt256.ofNat
      (MachineState.M (MachineState.M (UInt256.ofNat 3).toNat (⟨128⟩ : UInt256).toNat
        (⟨0⟩ : UInt256).toNat) (⟨128⟩ : UInt256).toNat (⟨0⟩ : UInt256).toNat) =
      (UInt256.ofNat 3) := by
    decide
  rw [hmin, byteArray_write_len_zero, haw] at rd767₀
  exact ⟨σ', z, o, A_in, callGas, k', C', hΘ', hosz,
    by simpa [initState] using! rd767₀⟩

set_option maxHeartbeats 1000000 in
theorem blindAuctionX_withdraw_callDepth {σ A I} {g : Sat256}
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨332⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hpos : withdrawAmountWord σ I ≠ ⟨0⟩)
    (hdepth : I.depth = 1024) :
    ∃ k C, RD fork blindAuctionBytecode I g (initState σ g A I) ⟨767⟩
      [⟨0⟩, ⟨128⟩, withdrawAmountWord σ I, withdrawSourceWord I, ⟨0⟩,
        withdrawAmountWord σ I, ⟨276⟩, blindAuctionSelWord I]
      (withdrawRehashMem I) (UInt256.ofNat 3) ByteArray.empty
      (withdrawZeroMap σ I) k C := by
  obtain ⟨gasArg, _, _, rd766⟩ := permSplit_true hperm (blindAuctionX_withdraw_toCall
    (σ := σ) (A := A) (I := I) (g := g)
    hwv hreach hpos)
  obtain ⟨k', C', rd767₀⟩ := rd766.callValueDepthLimit hperm
    ((Examples.BlindAuction.Bytecode.decodes_code (t := 754) rfl).drop 11 766 rfl).head hdepth (by evm_ov)
  have hmin : (min (⟨0⟩ : UInt256) (UInt256.ofNat ByteArray.empty.size)).toNat = 0 := by
    decide
  have haw : UInt256.ofNat
      (MachineState.M (MachineState.M (UInt256.ofNat 3).toNat (⟨128⟩ : UInt256).toNat
        (⟨0⟩ : UInt256).toNat) (⟨128⟩ : UInt256).toNat (⟨0⟩ : UInt256).toNat) =
      (UInt256.ofNat 3) := by
    decide
  rw [hmin, byteArray_write_len_zero, haw] at rd767₀
  exact ⟨k', C', by simpa [withdrawZeroMap, initState] using! rd767₀⟩

set_option maxHeartbeats 1000000 in
theorem blindAuctionX_withdraw_callInsufficient {σ A I} {g : Sat256}
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨332⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hpos : withdrawAmountWord σ I ≠ ⟨0⟩)
    (hbalance : ¬ withdrawAmountWord σ I ≤
      (withdrawZeroMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩ (·.balance)))
    (hdepth : I.depth.val < 1024) :
    ∃ k C, RD fork blindAuctionBytecode I g (initState σ g A I) ⟨767⟩
      [⟨0⟩, ⟨128⟩, withdrawAmountWord σ I, withdrawSourceWord I, ⟨0⟩,
        withdrawAmountWord σ I, ⟨276⟩, blindAuctionSelWord I]
      (withdrawRehashMem I) (UInt256.ofNat 3) ByteArray.empty
      (withdrawZeroMap σ I) k C := by
  obtain ⟨gasArg, _, _, rd766⟩ := permSplit_true hperm (blindAuctionX_withdraw_toCall
    (σ := σ) (A := A) (I := I) (g := g)
    hwv hreach hpos)
  obtain ⟨k', C', rd767₀⟩ :=
    RD.callValueInsufficientBalance rd766 hperm
      ((Examples.BlindAuction.Bytecode.decodes_code (t := 754) rfl).drop 11 766 rfl).head hbalance hdepth (by evm_ov)
  have hmin : (min (⟨0⟩ : UInt256) (UInt256.ofNat ByteArray.empty.size)).toNat = 0 := by
    decide
  have haw : UInt256.ofNat
      (MachineState.M (MachineState.M (UInt256.ofNat 3).toNat (⟨128⟩ : UInt256).toNat
        (⟨0⟩ : UInt256).toNat) (⟨128⟩ : UInt256).toNat (⟨0⟩ : UInt256).toNat) =
      (UInt256.ofNat 3) := by
    decide
  rw [hmin, byteArray_write_len_zero, haw] at rd767₀
  exact ⟨k', C', by simpa [withdrawZeroMap, initState] using! rd767₀⟩

theorem blindAuctionX_withdraw_afterCall_revert {σ A I} {g : Sat256}
    {acc : AccountMap} {o : ByteArray} {k C : ℕ}
    {amount : UInt256}
    (rd : RD fork blindAuctionBytecode I g (initState σ g A I) ⟨767⟩
      [⟨0⟩, ⟨128⟩, amount, withdrawSourceWord I, ⟨0⟩, amount, ⟨276⟩,
        blindAuctionSelWord I]
      (withdrawRehashMem I) (UInt256.ofNat 3) o acc k C)
    (hosz : o.size < UInt256.size) :
    RDrev fork blindAuctionBytecode g (initState σ g A I) := by
  exact (blindAuctionAfterCall rd hosz).2 rfl

theorem blindAuctionX_withdraw_afterCall_return {σ A I} {g : Sat256}
    {acc : AccountMap} {o : ByteArray} {k C : ℕ}
    {amount : UInt256}
    (rd : RD fork blindAuctionBytecode I g (initState σ g A I) ⟨767⟩
      [⟨1⟩, ⟨128⟩, amount, withdrawSourceWord I, ⟨0⟩, amount, ⟨276⟩,
        blindAuctionSelWord I]
      (withdrawRehashMem I) (UInt256.ofNat 3) o acc k C)
    (hosz : o.size < UInt256.size) :
    RDret fork blindAuctionBytecode g (initState σ g A I) acc ByteArray.empty := by
  exact (blindAuctionAfterCall rd hosz).1 (by decide)

theorem blindAuctionX_withdraw_callDepth_revert {σ A I} {g : Sat256}
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨332⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hpos : withdrawAmountWord σ I ≠ ⟨0⟩)
    (hdepth : I.depth = 1024) :
    RDrev fork blindAuctionBytecode g (initState σ g A I) := by
  obtain ⟨_, _, rd767⟩ :=
    blindAuctionX_withdraw_callDepth (g := g) hperm hwv hreach hpos hdepth
  exact (blindAuctionAfterCall rd767 (by decide)).2 rfl

theorem blindAuctionX_withdraw_callInsufficient_revert {σ A I} {g : Sat256}
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨332⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hpos : withdrawAmountWord σ I ≠ ⟨0⟩)
    (hbalance : ¬ withdrawAmountWord σ I ≤
      (withdrawZeroMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩ (·.balance)))
    (hdepth : I.depth.val < 1024) :
    RDrev fork blindAuctionBytecode g (initState σ g A I) := by
  obtain ⟨_, _, rd767⟩ :=
    blindAuctionX_withdraw_callInsufficient (g := g) hperm hwv hreach hpos hbalance hdepth
  exact (blindAuctionAfterCall rd767 (by decide)).2 rfl

theorem blindAuctionWithdrawBodyReverts_nonpayable {evm : EVM.State} {locals : Store}
    (h : evm.executionEnv.weiValue ≠ ⟨0⟩) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm locals
      withdrawTransition.body .reverted := by
  dsimp [withdrawTransition]
  exact bodyReverts_nonPayable h

/-- `withdraw()` body (pc 332) refines its transition. -/
theorem blindAuctionWithdrawBodyCore {σ A I}
    {g : UInt256}
    (hcode : I.code = blindAuctionBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x3c, 0xcf, 0xd6, 0x0b]⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨332⟩
      [blindAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ
      k C)
 :
    runtimeRefinementFor fork blindAuctionConfig blindAuctionContract
      σ g A I := by
  have _hsize : I.calldata.size < UInt256.size := hsize

  have hsz := blindAuctionWithdrawSelector_size hsel
  have hd := blindAuctionDispatch_withdraw (cd := I.calldata) hsel
  have hdec := blindAuctionDecode_withdraw (I := I) hsz
  by_cases hwv : I.weiValue = ⟨0⟩
  · by_cases hzero : withdrawAmountWord σ I = ⟨0⟩
    · have hzeroS : withdrawAmountWord σ I = ⟨0⟩ := hzero
      let evmS := initState σ (Sat256.ofUInt256 g) A I
      have hamountS :
          Stele.EVM.storageLoad evmS evmS.executionEnv.codeOwner
              (withdrawAmountSlot evmS.executionEnv) =
            withdrawAmountWord σ I := by
        simp [evmS, initState, withdrawAmountWord, Stele.EVM.storageLoad,
          State.lookupAccount, Account.lookupStorage]
      have hbody :
          ExecTransitionBody fork blindAuctionConfig blindAuctionContract evmS ∅
            withdrawTransition.body
            (.returned
              { contract := blindAuctionContract
                locals := withdrawAmountStore (withdrawAmountWord σ I) }
              evmS none) :=
        blindAuctionWithdrawBodyReturns_zero evmS (withdrawAmountWord σ I)
          (by simpa [evmS, initState] using hwv) hamountS hzeroS
      exact (blindAuctionX_withdraw_zero (g := Sat256.ofUInt256 g) hwv hreach hzero)
        |>.reEquivExecution hcode hd hdec hbody
          (returnEquiv.fallthrough rfl rfl (by
            simp [withdrawTransition, encodeReturnValues?, encodeABIValues?,
              encodeABIValuesFrom?, abiTupleHeadSize?]; rfl))
    · have hnonzero : withdrawAmountWord σ I ≠ ⟨0⟩ := hzero
      have hposS : withdrawAmountWord σ I ≠ ⟨0⟩ := hnonzero
      let evmS := initState σ (Sat256.ofUInt256 g) A I
      let evmSZero := withdrawZeroState evmS
      have hamountS :
          Stele.EVM.storageLoad evmS evmS.executionEnv.codeOwner
              (withdrawAmountSlot evmS.executionEnv) =
            withdrawAmountWord σ I := by
        simp [evmS, initState, withdrawAmountWord, Stele.EVM.storageLoad,
          State.lookupAccount, Account.lookupStorage]
      have hZeroMap : withdrawZeroMap σ I = withdrawZeroMap σ I := rfl
      by_cases hperm : I.perm = true
      swap
      · have hpf : I.perm = false := by simpa using hperm
        exact (permSplit_false hpf (blindAuctionX_withdraw_toCall (g := Sat256.ofUInt256 g)
            hwv hreach hnonzero)).reEquivStaticHalt hcode hd hdec
          (blindAuctionWithdrawBodyStatic evmS (withdrawAmountWord σ I)
            (by simpa [evmS, initState] using hwv) hamountS hposS
            (by simpa [evmS, initState] using hpf))
      by_cases hdepthEq : I.depth = 1024
      · let evmSFail : EVM.State :=
          { evmSZero with
            substate := (Ethereum.EVM.callSubstate fork evmSZero.accountMap
              (EVM.address evmSZero.executionEnv.source) evmSZero.substate) }
        have hcall :
            callViaEVM fork evmSZero (EVM.address evmSZero.executionEnv.source)
              (Int.ofNat (withdrawAmountWord σ I).toNat) ByteArray.empty
              (false, evmSFail, ByteArray.empty) := by
          apply callViaEVM.callNotMade
          · rfl
          · rfl
          · rintro ⟨_, hdepthNe⟩
            exact hdepthNe (by
              simpa [evmSZero, withdrawZeroState, withdrawClearedState, evmS, initState,
                storageStore_executionEnv] using hdepthEq)
        have hbody :
            ExecTransitionBody fork blindAuctionConfig blindAuctionContract evmS ∅
              withdrawTransition.body .reverted :=
          blindAuctionWithdrawBodyReverts_callFailure (hperm := by assumption) evmS evmSFail
            (withdrawAmountWord σ I) ByteArray.empty
            (by simpa [evmS, initState] using hwv) hamountS hposS
            (by simpa [evmSZero] using hcall)
        exact (blindAuctionX_withdraw_callDepth_revert (g := Sat256.ofUInt256 g)
            hperm hwv hreach hnonzero hdepthEq)
          |>.reEquivExecutionRevert hcode hd hdec hbody
      · have hdepthLt : I.depth.val < 1024 := by
          have hle : I.depth.val ≤ 1024 := Nat.le_of_lt_succ I.depth.isLt
          have hneVal : I.depth.val ≠ 1024 := by
            intro hv
            apply hdepthEq
            exact Fin.ext hv
          omega
        by_cases hbalance : withdrawAmountWord σ I ≤
            (withdrawZeroMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩ (·.balance))
        · obtain ⟨σ', z, out, A_in, callGas, kCall, CCall, hTheta, houtsz, rd767⟩ :=
            blindAuctionX_withdraw_callMade (g := Sat256.ofUInt256 g) hperm hwv hreach
              hzero hbalance hdepthLt
          obtain ⟨g'', A', hThetaEq⟩ := hTheta
          let evmEZero : EVM.State :=
            { initState σ (Sat256.ofUInt256 g) A I with
              accountMap := withdrawZeroMap σ I }
          let evmECall : EVM.State :=
            { evmEZero with accountMap := σ', substate := A' }
          let targetE : EVM.Address := AccountAddress.ofUInt256 (withdrawSourceWord I)
          let valueE : ℤ := Int.ofNat (withdrawAmountWord σ I).toNat
          have hcallE :
              callViaEVM fork evmEZero targetE valueE ByteArray.empty (z, evmECall, out) := by
            refine callViaEVM.callMade
              (valueWord := withdrawAmountWord σ I)
              (σ' := σ') (g' := g'') (A' := A')
              ?_ ?_ ?_ ?_ ?_
            · exact (wordOfInt_ofNat_toNat (withdrawAmountWord σ I)).symm
            · refine ⟨callGas, A_in, ?_⟩
              simpa [evmEZero, targetE, valueE, initState, hperm, accountAddress_roundtrip,
                withdrawSourceWord] using hThetaEq
            · simp [evmECall]
            · simpa [evmEZero, initState] using hbalance
            · intro hd'
              exact hdepthEq (by simpa [evmEZero, initState] using hd')
          have hAddressId (a : AccountAddress) : EVM.address a = a := by
            apply Fin.ext
            simp [EVM.address, EVM.uintN]
            exact Nat.mod_eq_of_lt a.isLt
          have hTargetEq : targetE = EVM.address evmSZero.executionEnv.source := by
            calc
              targetE = I.source := by
                simpa [targetE, withdrawSourceWord] using accountAddress_roundtrip I.source
              _ = EVM.address evmSZero.executionEnv.source := by
                simp [evmSZero, withdrawZeroState, withdrawClearedState, evmS, initState,
                  storageStore_executionEnv, hAddressId]
          have hValueEq : valueE = Int.ofNat (withdrawAmountWord σ I).toNat := by
            rfl
          have hZeroState : evmEZero = evmSZero := by
            have hMap : evmEZero.accountMap = evmSZero.accountMap := by
              change withdrawZeroMap σ I =
                (Stele.EVM.storageStore (initState σ (Sat256.ofUInt256 g) A I)
                  I.codeOwner (withdrawAmountSlot I) ⟨0⟩).accountMap
              rw [withdrawZeroMap, storageStore_accountMap]
              rfl
            calc
              evmEZero = {evmS with accountMap := evmEZero.accountMap} := by rfl
              _ = {evmS with accountMap := evmSZero.accountMap} := by
                exact congrArg (fun accounts => {evmS with accountMap := accounts}) hMap
              _ = evmSZero := by
                unfold evmSZero withdrawZeroState withdrawClearedState Stele.EVM.storageStore
                cases evmS.lookupAccount evmS.executionEnv.codeOwner <;>
                  simp [Option.option, State.setAccount]
          let evmSCall : EVM.State :=
            { evmSZero with accountMap := σ', substate := A' }
          have hcallS :
              callViaEVM fork evmSZero (EVM.address evmSZero.executionEnv.source)
                (Int.ofNat (withdrawAmountWord σ I).toNat) ByteArray.empty
                (z, evmSCall, out) := by
            simpa [evmSCall, hTargetEq, hValueEq, ← hZeroState, evmECall] using hcallE
          cases z
          · have hbody :
                ExecTransitionBody fork blindAuctionConfig blindAuctionContract evmS ∅
                  withdrawTransition.body .reverted :=
              blindAuctionWithdrawBodyReverts_callFailure (hperm := by assumption) evmS evmSCall
                (withdrawAmountWord σ I) out
                (by simpa [evmS, initState] using hwv) hamountS hposS
                (by simpa [evmSZero] using hcallS)
            exact (blindAuctionX_withdraw_afterCall_revert
                (g := Sat256.ofUInt256 g) (by simpa using rd767) houtsz)
              |>.reEquivExecutionRevert hcode hd hdec hbody
          · have hbody :
                ExecTransitionBody fork blindAuctionConfig blindAuctionContract evmS ∅
                  withdrawTransition.body
                  (.returned
                    { contract := blindAuctionContract
                      locals := withdrawCallStore (withdrawAmountWord σ I) true out }
                    evmSCall none) :=
              blindAuctionWithdrawBodyReturns_callSuccess (hperm := by assumption) evmS evmSCall
                (withdrawAmountWord σ I) out
                (by simpa [evmS, initState] using hwv) hamountS hposS
                (by simpa [evmSZero] using hcallS)
            have hret : RDret fork blindAuctionBytecode (Sat256.ofUInt256 g)
                (initState σ (Sat256.ofUInt256 g) A I)
                σ' ByteArray.empty :=
              blindAuctionX_withdraw_afterCall_return (g := Sat256.ofUInt256 g)
                (by simpa using rd767) houtsz
            exact hret.reEquivExecutionGen hcode hd hdec hbody
              (by simp [evmSCall])
              (returnEquiv.fallthrough rfl rfl (by
            simp [withdrawTransition, encodeReturnValues?, encodeABIValues?,
              encodeABIValuesFrom?, abiTupleHeadSize?]; rfl))
        · let evmSFail : EVM.State :=
            { evmSZero with
              substate := (Ethereum.EVM.callSubstate fork evmSZero.accountMap
                (EVM.address evmSZero.executionEnv.source) evmSZero.substate) }
          have hBalEq :
              (withdrawZeroMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩ (·.balance)) =
                (withdrawZeroMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩ (·.balance)) :=
            accountMap_balance_eq_of_eq hZeroMap I.codeOwner
          have hcall :
              callViaEVM fork evmSZero (EVM.address evmSZero.executionEnv.source)
                (Int.ofNat (withdrawAmountWord σ I).toNat) ByteArray.empty
                (false, evmSFail, ByteArray.empty) := by
            apply callViaEVM.callNotMade
            · rfl
            · rfl
            · rintro ⟨hvalueBal, _⟩
              rw [wordOfInt_ofNat_toNat] at hvalueBal
              have hvalueBalS :
                    withdrawAmountWord σ I ≤
                      (withdrawZeroMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩
                        (·.balance)) := by
                simpa [evmSZero, withdrawZeroState, withdrawClearedState, evmS, initState,
                  withdrawZeroMap, storageStore_accountMap,
                  storageStore_executionEnv] using hvalueBal
              exact hbalance (by simpa using hvalueBalS)
          have hbody :
              ExecTransitionBody fork blindAuctionConfig blindAuctionContract evmS ∅
                withdrawTransition.body .reverted :=
            blindAuctionWithdrawBodyReverts_callFailure (hperm := by assumption) evmS evmSFail
              (withdrawAmountWord σ I) ByteArray.empty
              (by simpa [evmS, initState] using hwv) hamountS hposS
              (by simpa [evmSZero] using hcall)
          exact (blindAuctionX_withdraw_callInsufficient_revert (g := Sat256.ofUInt256 g)
              hperm hwv hreach hzero hbalance hdepthLt)
            |>.reEquivExecutionRevert hcode hd hdec hbody
  · have hrev := blindAuctionX_withdraw_nonpayable (g := Sat256.ofUInt256 g) hwv hreach
    have hbody :
        ExecTransitionBody fork blindAuctionConfig blindAuctionContract
          (initState σ (Sat256.ofUInt256 g) A I) ∅
          withdrawTransition.body .reverted := by
      exact blindAuctionWithdrawBodyReverts_nonpayable
        (by simp only [initState]; exact hwv)
    exact hrev.reEquivExecutionRevert hcode hd hdec hbody

end BlindAuction
