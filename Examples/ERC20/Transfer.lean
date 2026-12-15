import Examples.ERC20.BalanceOf
import Examples.ERC20.Approve

variable {fork : Ethereum.Fork}

-- Concrete decoder facts must reduce the empty padding of a complete PUSH operand.
set_option allowUnsafeReducibility true in
attribute [local semireducible] ByteArray.zeroes

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 1000000

namespace ERC20

/-! ## ABI decode and source-level body for `transfer(address,uint256)` -/

/-- The raw ABI word for `transfer`'s `to` argument. -/
abbrev transferToWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨0⟩ : UInt256).toNat 32)

/-- The raw ABI word for `transfer`'s `value` argument. -/
abbrev transferValueWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨32⟩ : UInt256).toNat 32)

abbrev transferToValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (transferToWord I).toNat)

abbrev transferValueValue (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (transferValueWord I).toNat)

abbrev transferStore (I : ExecutionEnv) : Store :=
  ((∅ : Store).insert "to" (transferToValue I)).insert "value" (transferValueValue I)

def transferSenderSlot (evm : EVM.State) : UInt256 :=
  erc20BalanceOfSlot (.address evm.executionEnv.source)

def transferSenderSlotI (I : ExecutionEnv) : UInt256 :=
  erc20BalanceOfSlot (.address I.source)

def transferToSlot (I : ExecutionEnv) : UInt256 :=
  erc20BalanceOfSlot (.address (AccountAddress.ofNat (transferToWord I).toNat))

def transferFromBalanceWord (evm : EVM.State) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (transferSenderSlot evm)

abbrev transferFromBalanceValue (evm : EVM.State) : Value :=
  .int (Int.ofNat (transferFromBalanceWord evm).toNat)

abbrev transferStoreFromBalance (_evm : EVM.State) (I : ExecutionEnv) : Store :=
  transferStore I

def transferDebitWord (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat ((transferFromBalanceWord evm).toNat - (transferValueWord I).toNat)

def transferAfterDebitState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner (transferSenderSlot evm)
    (transferDebitWord evm I)

theorem transferAfterDebit_codeOwner (evm : EVM.State) (I : ExecutionEnv) :
    (transferAfterDebitState evm I).executionEnv.codeOwner = evm.executionEnv.codeOwner := by
  simp only [transferAfterDebitState, Stele.EVM.storageStore, State.lookupAccount]
  cases evm.accountMap.get? evm.executionEnv.codeOwner with
  | none => rfl
  | some acc => simp only [Option.option, State.setAccount, Account.updateStorage]

def transferToBalanceWord (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  Stele.EVM.storageLoad (transferAfterDebitState evm I) evm.executionEnv.codeOwner (transferToSlot I)

abbrev transferToBalanceValue (evm : EVM.State) (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (transferToBalanceWord evm I).toNat)

abbrev transferStoreToBalance (_evm : EVM.State) (I : ExecutionEnv) : Store :=
  transferStore I

def transferNewToNat (evm : EVM.State) (I : ExecutionEnv) : ℕ :=
  (transferToBalanceWord evm I).toNat + (transferValueWord I).toNat

def transferNewToWord (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat (transferNewToNat evm I)

abbrev transferNewToValue (evm : EVM.State) (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (transferNewToNat evm I))

abbrev transferStoreNewToBalance (_evm : EVM.State) (I : ExecutionEnv) : Store :=
  transferStore I

def transferPostState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  Stele.EVM.storageStore (transferAfterDebitState evm I) evm.executionEnv.codeOwner
    (transferToSlot I) (transferNewToWord evm I)

theorem transferNewToWord_toNat (evm : EVM.State) (I : ExecutionEnv)
    (hfit : transferNewToNat evm I < UInt256.size) :
    (transferNewToWord evm I).toNat = transferNewToNat evm I := by
  unfold transferNewToWord
  exact ulit_toNat' _ hfit

theorem erc20Decode_transfer_ok {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (transferToWord I).toNat < EVM.addressModulus) :
    decodeCalldata (transferTransition.params.map Param.name)
      (transitionSignature transferTransition).paramTypes I.calldata = some (transferStore I) := by
  show decodeCalldata ["to", "value"] [addr, uint256] I.calldata = _
  simpa [addr, uint256, abiUInt256, transferStore, transferToValue, transferValueValue,
    transferToWord, transferValueWord, calldataWord]
    using! decodeCalldata_addr_uint256_ok
      (cd := I.calldata) (x := "to") (y := "value") hsz68 hbig hcanon

theorem erc20Decode_transfer_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 68) :
    decodeCalldata (transferTransition.params.map Param.name)
      (transitionSignature transferTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["to", "value"] [addr, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256]
    using! decodeCalldata_addr_uint256_none_short
      (cd := I.calldata) (x := "to") (y := "value") hsz4 hshort

theorem erc20Decode_transfer_none_noncanon {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hnc : ¬ (transferToWord I).toNat < EVM.addressModulus) :
    decodeCalldata (transferTransition.params.map Param.name)
      (transitionSignature transferTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["to", "value"] [addr, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256, calldataWord, transferToWord]
    using! decodeCalldata_addr_uint256_none_noncanon
      (cd := I.calldata) (x := "to") (y := "value") hsz68 hbig hnc

theorem erc20Decode_transfer_none_huge {I : ExecutionEnv}
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (transferTransition.params.map Param.name)
      (transitionSignature transferTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["to", "value"] [addr, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256]
    using! decodeCalldata_addr_uint256_none_huge
      (cd := I.calldata) (x := "to") (y := "value") hbig

theorem transferStore_to (I : ExecutionEnv) :
    (transferStore I).get? "to" = some (transferToValue I) := by
  rw [transferStore, store_get_ne _ _ (by decide), store_get_self]

theorem transferStore_value (I : ExecutionEnv) :
    (transferStore I).get? "value" = some (transferValueValue I) := by
  rw [transferStore, store_get_self]

theorem transferStore_balanceOf (I : ExecutionEnv) :
    (transferStore I).get? "balanceOf" = none := by
  rw [transferStore, store_get_ne _ _ (by decide), store_get_ne _ _ (by decide)]
  simp

theorem transferStoreFromBalance_value (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreFromBalance evm I).get? "value" = some (transferValueValue I) := by
  exact transferStore_value I

theorem transferStoreFromBalance_to (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreFromBalance evm I).get? "to" = some (transferToValue I) := by
  exact transferStore_to I

theorem transferStoreFromBalance_to_getElem? (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreFromBalance evm I)["to"]? = some (transferToValue I) := by
  rw [← Std.HashMap.get?_eq_getElem?, transferStoreFromBalance_to]

theorem transferStoreFromBalance_balanceOf (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreFromBalance evm I).get? "balanceOf" = none := by
  exact transferStore_balanceOf I

theorem transferStoreToBalance_value (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreToBalance evm I).get? "value" = some (transferValueValue I) := by
  exact transferStore_value I

theorem transferStoreNewToBalance_to (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreNewToBalance evm I).get? "to" = some (transferToValue I) := by
  exact transferStore_to I

theorem transferStoreNewToBalance_to_getElem? (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreNewToBalance evm I)["to"]? = some (transferToValue I) := by
  rw [← Std.HashMap.get?_eq_getElem?, transferStoreNewToBalance_to]

theorem transferStoreNewToBalance_value (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreNewToBalance evm I).get? "value" = some (transferValueValue I) := by
  exact transferStore_value I

theorem transferStoreNewToBalance_balanceOf (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreNewToBalance evm I).get? "balanceOf" = none := by
  exact transferStore_balanceOf I

theorem evalExpr_transfer_sender (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config { contract := erc20Contract, locals := transferStore I } evm
      sender = .ok (.address evm.executionEnv.source) := by
  simp [sender, evalExpr?, envValue, pure]

theorem evalExpr_transfer_to (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config { contract := erc20Contract, locals := transferStore I } evm
      (.var "to") = .ok (transferToValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStore_to]

theorem evalExpr_transfer_to_fromBalance (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferStoreFromBalance evm I } evm'
      (.var "to") = .ok (transferToValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStoreFromBalance_to]

theorem evalExpr_transfer_to_newToBalance (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferStoreNewToBalance evm I } evm'
      (.var "to") = .ok (transferToValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStoreNewToBalance_to]

theorem evalExpr_transfer_value (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config { contract := erc20Contract, locals := transferStore I } evm
      (.var "value") = .ok (transferValueValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStore_value]

theorem evalExpr_transfer_value_newToBalance (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferStoreNewToBalance evm I } evm'
      (.var "value") = .ok (transferValueValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStoreNewToBalance_value]

/-- The `Transfer(msg.sender, to, value)` event arguments evaluate at the final frame. -/
theorem evalExprs_transfer_event (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExprs? erc20Config { contract := erc20Contract, locals := transferStoreNewToBalance evm I }
      evm' [sender, .var "to", .var "value"]
      = .ok [.address evm'.executionEnv.source, transferToValue I, transferValueValue I] := by
  simp [evalExprs?, evalExpr_transfer_to_newToBalance, evalExpr_transfer_value_newToBalance,
    sender, evalExpr?, envValue, EvalResult.bind, bind, pure]

def transferSenderEvaledRef (evm : EVM.State) : EvaledStorageRef :=
  { base := "balanceOf", steps := [.mindex (.address evm.executionEnv.source)] }

theorem evalStorageRef_transfer_sender_balance (evm : EVM.State) (I : ExecutionEnv) :
    evalStorageRef erc20Config { contract := erc20Contract, locals := transferStore I } evm
      (balanceOfRef sender) = .ok (transferSenderEvaledRef evm) := by
  simp [evalStorageRef, evalStorageRefStep, balanceOfRef, sender, envValue,
    transferSenderEvaledRef, valueToKey?, EvalResult.seqList, EvalResult.bind,
    EvalResult.ofOption, bind, pure, evalExpr?]

theorem evalExpr_transfer_sender_balance (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config { contract := erc20Contract, locals := transferStore I } evm
      (.storage (balanceOfRef sender)) = .ok (transferFromBalanceValue evm) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int)
    (hbase := by simp [transferStore, balanceOfRef])
    (her := evalStorageRef_transfer_sender_balance evm I)
    (hty := by simp [storageTypeAt?, transferSenderEvaledRef, erc20Contract, erc20StorageDecls,
       uint256Storage, storageTypeStep?])
    (hloc := erc20Config_storage_balanceOf (.address evm.executionEnv.source))]
  simp [transferSenderEvaledRef, transferSenderSlot, transferFromBalanceWord,
    show erc20Uint256Loc = uint256Loc from rfl, storageLocLoad_uint256]

theorem evalStorageRef_transfer_sender_balance_fromBalance
    (evm : EVM.State) (I : ExecutionEnv) :
    evalStorageRef erc20Config
      { contract := erc20Contract, locals := transferStoreFromBalance evm I } evm
      (balanceOfRef sender) = .ok (transferSenderEvaledRef evm) := by
  simp [evalStorageRef, evalStorageRefStep, balanceOfRef, sender, envValue,
    transferSenderEvaledRef, valueToKey?, EvalResult.seqList, EvalResult.bind,
    EvalResult.ofOption, bind, pure, evalExpr?]

def transferToEvaledRef (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "balanceOf",
    steps := [.mindex (.address (AccountAddress.ofNat (transferToWord I).toNat))] }

theorem evalStorageRef_transfer_to_balance_fromBalance
    (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalStorageRef erc20Config
      { contract := erc20Contract, locals := transferStoreFromBalance evm I } evm'
      (balanceOfRef (.var "to")) = .ok (transferToEvaledRef I) := by
  simp [evalStorageRef, evalStorageRefStep, balanceOfRef, transferToEvaledRef,
    transferToValue, valueToKey?, EvalResult.seqList, EvalResult.bind, EvalResult.ofOption,
    bind, pure, evalExpr_transfer_to_fromBalance]

theorem evalStorageRef_transfer_to_balance_newToBalance
    (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalStorageRef erc20Config
      { contract := erc20Contract, locals := transferStoreNewToBalance evm I } evm'
      (balanceOfRef (.var "to")) = .ok (transferToEvaledRef I) := by
  simp [evalStorageRef, evalStorageRefStep, balanceOfRef, transferToEvaledRef,
    transferToValue, valueToKey?, EvalResult.seqList, EvalResult.bind, EvalResult.ofOption,
    bind, pure, evalExpr_transfer_to_newToBalance]

theorem evalExpr_transfer_require_from_true (evm : EVM.State) (I : ExecutionEnv)
    (henough : (transferValueWord I).toNat ≤ (transferFromBalanceWord evm).toNat) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferStoreFromBalance evm I } evm
      (.binary .ge (.storage (balanceOfRef sender)) (.var "value")) = .ok (.bool true) := by
  conv_lhs => unfold evalExpr?
  rw [evalExpr_transfer_sender_balance evm I]
  simp [evalExpr?, EvalResult.bind, bind, pure, EvalResult.ofOption,
    evalBinaryOp?, transferStoreFromBalance, transferStore,
    transferFromBalanceValue, transferValueValue]
  exact henough

theorem evalExpr_transfer_require_from_false (evm : EVM.State) (I : ExecutionEnv)
    (hlt : (transferFromBalanceWord evm).toNat < (transferValueWord I).toNat) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferStoreFromBalance evm I } evm
      (.binary .ge (.storage (balanceOfRef sender)) (.var "value")) = .ok (.bool false) := by
  conv_lhs => unfold evalExpr?
  rw [evalExpr_transfer_sender_balance evm I]
  simp [evalExpr?, EvalResult.bind, bind, pure, EvalResult.ofOption,
    evalBinaryOp?, transferStoreFromBalance, transferStore,
    transferFromBalanceValue, transferValueValue]
  omega

theorem evalExpr_transfer_debit (evm : EVM.State) (I : ExecutionEnv)
    (henough : (transferValueWord I).toNat ≤ (transferFromBalanceWord evm).toNat) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferStoreFromBalance evm I } evm
      (.binary .sub (.storage (balanceOfRef sender)) (.var "value")) =
        .ok (.int (Int.ofNat (transferDebitWord evm I).toNat)) := by
  have hsub :
      Int.ofNat (transferFromBalanceWord evm).toNat -
          Int.ofNat (transferValueWord I).toNat =
        Int.ofNat ((transferFromBalanceWord evm).toNat - (transferValueWord I).toNat) := by
    exact (Int.ofNat_sub henough).symm
  have htoNat : (transferDebitWord evm I).toNat =
      (transferFromBalanceWord evm).toNat - (transferValueWord I).toNat := by
    unfold transferDebitWord
    exact ulit_toNat' _ (lt_of_le_of_lt (Nat.sub_le _ _) (transferFromBalanceWord evm).val.isLt)
  conv_lhs => unfold evalExpr?
  rw [evalExpr_transfer_sender_balance]
  simp [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure,
    transferStoreFromBalance, transferStore, evalBinaryOp?, transferFromBalanceValue,
    transferValueValue, hsub, htoNat]
  exact hsub

theorem transferAssignSender (evm : EVM.State) (I : ExecutionEnv) :
    assignStorageRef? erc20Config
      { contract := erc20Contract, locals := transferStoreFromBalance evm I } evm
      .storage (balanceOfRef sender) (.int (Int.ofNat (transferDebitWord evm I).toNat)) =
        .ok ({ contract := erc20Contract, locals := transferStoreFromBalance evm I },
          transferAfterDebitState evm I) := by
  simp only [balanceOfRef]
  apply assignStorageRef_storage_scalar (hbackend := rfl)
      (hleaf := Or.inl ⟨_, rfl⟩) (ty := uint256Storage)
      (hbase := by simp [transferStoreFromBalance, balanceOfRef])
      (her := evalStorageRef_transfer_sender_balance_fromBalance evm I)
      (hty := by simp [storageTypeAt?, transferSenderEvaledRef, erc20Contract, erc20StorageDecls,
         uint256Storage, storageTypeStep?])
      (hloc := erc20Config_storage_balanceOf (.address evm.executionEnv.source))
  erw [storageLocStore_uint256]
  simp [transferAfterDebitState, transferSenderSlot]

theorem evalExpr_transfer_to_balance (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferStoreFromBalance evm I }
      (transferAfterDebitState evm I) (.storage (balanceOfRef (.var "to"))) =
        .ok (transferToBalanceValue evm I) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int)
    (hbase := by simp [transferStoreFromBalance, balanceOfRef])
    (her := evalStorageRef_transfer_to_balance_fromBalance evm (transferAfterDebitState evm I) I)
    (hty := by simp [storageTypeAt?, transferToEvaledRef, erc20Contract, erc20StorageDecls,
       uint256Storage, storageTypeStep?])
    (hloc := erc20Config_storage_balanceOf
      (.address (AccountAddress.ofNat (transferToWord I).toNat)))]
  simp [transferToEvaledRef, transferToSlot, transferToBalanceWord,
    show erc20Uint256Loc = uint256Loc from rfl, storageLocLoad_uint256,
      transferAfterDebit_codeOwner]

theorem evalExpr_transfer_newToBalance (evm : EVM.State) (I : ExecutionEnv)
    (hfit : transferNewToNat evm I < UInt256.size) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferStoreToBalance evm I }
      (transferAfterDebitState evm I)
      (valueInUInt256 (.binary .add (.storage (balanceOfRef (.var "to"))) (.var "value"))) =
        .ok (transferNewToValue evm I) := by
  have hlt : ¬ Int.ofNat (transferNewToNat evm I) ≥ (2 : Int) ^ 256 := by
    exact not_le.mpr (Int.ofNat_lt.mpr (by simpa [UInt256.size] using hfit))
  conv_lhs =>
    unfold valueInUInt256
    unfold evalExpr?
  simp only [evalExpr?, evalExpr_transfer_to_balance]
  simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [transferStoreToBalance_value]
  simp [evalBinaryOp?, transferToBalanceValue, transferValueValue, transferNewToValue,
    transferNewToNat, uint256Int, hlt]
  constructor
  · omega
  · have hfitNat :
        (transferToBalanceWord evm I).toNat + (transferValueWord I).toNat < 2 ^ 256 := by
      simpa [transferNewToNat, UInt256.size] using hfit
    omega

theorem evalExpr_transfer_newToBalance_revert (evm : EVM.State) (I : ExecutionEnv)
    (hover : UInt256.size ≤ transferNewToNat evm I) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferStoreToBalance evm I }
      (transferAfterDebitState evm I)
      (valueInUInt256 (.binary .add (.storage (balanceOfRef (.var "to"))) (.var "value"))) =
        .revert := by
  have hge : Int.ofNat (transferNewToNat evm I) ≥ (2 : Int) ^ 256 := by
    rw [UInt256.size] at hover
    exact Int.ofNat_le.mpr hover
  conv_lhs =>
    unfold valueInUInt256
    unfold evalExpr?
  simp only [evalExpr?, evalExpr_transfer_to_balance]
  simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [transferStoreToBalance_value]
  simp [evalBinaryOp?, transferToBalanceValue, transferValueValue, transferNewToValue,
    transferNewToNat, uint256Int]
  intro _
  simpa [transferNewToNat] using hge

theorem transferAssignTo (evm : EVM.State) (I : ExecutionEnv)
    (hfit : transferNewToNat evm I < UInt256.size) :
    assignStorageRef? erc20Config
      { contract := erc20Contract, locals := transferStoreNewToBalance evm I }
      (transferAfterDebitState evm I) .storage (balanceOfRef (.var "to"))
      (transferNewToValue evm I) =
        .ok ({ contract := erc20Contract, locals := transferStoreNewToBalance evm I },
          transferPostState evm I) := by
  simp only [balanceOfRef]
  apply assignStorageRef_storage_scalar (hbackend := rfl)
      (hleaf := Or.inl ⟨_, rfl⟩) (ty := uint256Storage)
      (hbase := by simp [transferStoreNewToBalance, balanceOfRef])
      (her := evalStorageRef_transfer_to_balance_newToBalance evm (transferAfterDebitState evm I) I)
      (hty := by simp [storageTypeAt?, transferToEvaledRef, erc20Contract, erc20StorageDecls,
         uint256Storage, storageTypeStep?])
      (hloc := erc20Config_storage_balanceOf
        (.address (AccountAddress.ofNat (transferToWord I).toNat)))
  rw [← transferNewToWord_toNat evm I hfit]
  erw [storageLocStore_uint256]
  simp [transferPostState, transferToSlot, transferAfterDebit_codeOwner]

theorem erc20TransferBodyReturns (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (henough : (transferValueWord I).toNat ≤ (transferFromBalanceWord evm).toNat)
    (hfit : transferNewToNat evm I < UInt256.size)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork erc20Config erc20Contract evm (transferStore I)
      transferTransition.body
      (.returned { contract := erc20Contract, locals := transferStoreNewToBalance evm I }
        (transferPostState evm I) (some [(.bool true)])) := by
  refine ExecFuncBody.execBlockRet ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transfer_require_from_true evm I henough)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (Or.inr hperm) (evalExpr_transfer_debit evm I henough)
      (transferAssignSender evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (Or.inr (by simpa [transferAfterDebitState] using hperm))
      (evalExpr_transfer_newToBalance evm I hfit)
      (transferAssignTo evm I hfit)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.emit (by simpa [transferPostState, transferAfterDebitState] using hperm)
      (evalExprs_transfer_event evm (transferPostState evm I) I)) ?_
  exact ExecBlock.consReturn (ExecStmt.return (by simp [evalExprs?, evalExpr?, EvalResult.bind, bind, pure]))

/-- Static mode: the body halts at its first storage write (the sender debit). -/
theorem erc20TransferBodyStatic (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (henough : (transferValueWord I).toNat ≤ (transferFromBalanceWord evm).toNat)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork erc20Config erc20Contract evm (transferStore I)
      transferTransition.body .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transfer_require_from_true evm I henough)) ?_
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (evalExpr_transfer_debit evm I henough) (transferAssignSender evm I)
      hperm)

theorem erc20TransferBodyReverts_insufficient (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hlt : (transferFromBalanceWord evm).toNat < (transferValueWord I).toNat) :
    ExecTransitionBody fork erc20Config erc20Contract evm (transferStore I)
      transferTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (evalExpr_transfer_require_from_false evm I hlt))

theorem erc20TransferBodyReverts_overflow (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (henough : (transferValueWord I).toNat ≤ (transferFromBalanceWord evm).toNat)
    (hover : UInt256.size ≤ transferNewToNat evm I)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork erc20Config erc20Contract evm (transferStore I)
      transferTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transfer_require_from_true evm I henough)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (Or.inr hperm) (evalExpr_transfer_debit evm I henough)
      (transferAssignSender evm I)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.assignExprRevert (evalExpr_transfer_newToBalance_revert evm I hover))

/-! ## EVM scratch memory and slot facts for `transfer(address,uint256)` -/

abbrev transferSenderWord (I : ExecutionEnv) : UInt256 :=
  approveOwnerWord I

def transferTransferTopic : UInt256 :=
  ⟨0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef⟩

theorem balanceOfKeccakSlot_word (owner : UInt256)
    (hcanon : owner.toNat < EVM.addressModulus) :
    UInt256.ofNat (fromByteArrayBigEndian
        (Ethereum.KEC ((balanceOfHashMem owner).readWithPadding 0 64)))
      = erc20BalanceOfSlot (.address (AccountAddress.ofNat owner.toNat)) := by
  rw [balanceOfHashMem_read0_64]
  unfold erc20BalanceOfSlot erc20MappingSlot
  rw [keyValueToWord_address_of_canonical _ hcanon]
  exact mappingSlot_single owner ⟨0⟩

theorem transferSenderKeccakSlot (I : ExecutionEnv) :
    UInt256.ofNat (fromByteArrayBigEndian
        (Ethereum.KEC ((balanceOfHashMem (transferSenderWord I)).readWithPadding 0 64)))
      = transferSenderSlotI I := by
  rw [balanceOfKeccakSlot_word (transferSenderWord I) (approveOwnerWord_canonical I)]
  unfold transferSenderSlotI transferSenderWord
  rw [approveOwner_ofNat]

theorem transferToKeccakSlot (I : ExecutionEnv)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus) :
    UInt256.ofNat (fromByteArrayBigEndian
        (Ethereum.KEC ((balanceOfHashMem (transferToWord I)).readWithPadding 0 64)))
      = transferToSlot I := by
  rw [balanceOfKeccakSlot_word (transferToWord I) hcanonTo]
  rfl

/-- Transfer stores a balance owner key at scratch offset `0x00` before it stores base slot `0`. -/
def transferBalanceOwnerMem (owner : UInt256) : ByteArray :=
  (UInt256.toByteArray owner).write 0 solcFreePtrMem 0 32

theorem transferBalanceOwnerMem_size (owner : UInt256) :
    (transferBalanceOwnerMem owner).size = 96 := by
  unfold transferBalanceOwnerMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [solcFreePtrMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    ByteArray.size_extract, solcFreePtrMem_size, toByteArray_size]
  omega

theorem transferBalanceOwnerMem_writeSlot (owner : UInt256) :
    (UInt256.toByteArray (⟨0⟩ : UInt256)).write 0 (transferBalanceOwnerMem owner) 32 32 =
      balanceOfHashMem owner := by
  unfold transferBalanceOwnerMem balanceOfHashMem balanceOfBaseSlotMem
  rw [write32_eq _ solcFreePtrMem 0 (by rw [toByteArray_size])
      (by rw [solcFreePtrMem_size]; omega)]
  rw [write32_eq _ _ 32 (by rw [toByteArray_size]) (by
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
      ByteArray.size_extract, ByteArray.size_extract, solcFreePtrMem_size, toByteArray_size]
    omega)]
  rw [write32_eq _ solcFreePtrMem 32 (by rw [toByteArray_size])
      (by rw [solcFreePtrMem_size]; omega)]
  rw [write32_eq _ _ 0 (by rw [toByteArray_size]) (by
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
      ByteArray.size_extract, ByteArray.size_extract, solcFreePtrMem_size, toByteArray_size]
    omega)]
  have hownerFull : (UInt256.toByteArray owner).extract 0 32 = UInt256.toByteArray owner := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray owner).size ≤ 32
      rw [toByteArray_size])
  have hzeroFull :
      (UInt256.toByteArray (⟨0⟩ : UInt256)).extract 0 32 =
        UInt256.toByteArray (⟨0⟩ : UInt256) := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray (⟨0⟩ : UInt256)).size ≤ 32
      rw [toByteArray_size])
  rw [hownerFull, hzeroFull]
  have hsolc0 : solcFreePtrMem.extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  rw [hsolc0, ByteArray.empty_append]
  rw [show 0 + 32 = 32 from rfl, show 32 + 32 = 64 from rfl, solcFreePtrMem_size]
  have hleft0 :
      (UInt256.toByteArray owner ++ solcFreePtrMem.extract 32 96).extract 0 32 =
        UInt256.toByteArray owner := by
    rw [extract_append_left _ _ _ _ (by rw [toByteArray_size])]
    exact hownerFull
  rw [hleft0]
  have hleftTail :
      (UInt256.toByteArray owner ++ solcFreePtrMem.extract 32 96).extract 64
          (UInt256.toByteArray owner ++ solcFreePtrMem.extract 32 96).size =
        solcFreePtrMem.extract 64 96 := by
    rw [extract_append_right_window _ _ _ _ (by rw [toByteArray_size]; omega)]
    rw [ByteArray.size_append, toByteArray_size, ByteArray.size_extract, solcFreePtrMem_size]
    rw [extract_extract_BA]
    rfl
  rw [hleftTail]
  have hrightZero :
      (solcFreePtrMem.extract 0 32 ++ UInt256.toByteArray (⟨0⟩ : UInt256) ++
          solcFreePtrMem.extract 64 96).extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  rw [hrightZero, ByteArray.empty_append]
  have hrightTail :
      (solcFreePtrMem.extract 0 32 ++ UInt256.toByteArray (⟨0⟩ : UInt256) ++
          solcFreePtrMem.extract 64 96).extract 32
        (solcFreePtrMem.extract 0 32 ++ UInt256.toByteArray (⟨0⟩ : UInt256) ++
          solcFreePtrMem.extract 64 96).size =
      UInt256.toByteArray (⟨0⟩ : UInt256) ++ solcFreePtrMem.extract 64 96 := by
    rw [ByteArray.append_assoc]
    exact extract_append_right' _ _ _ _
      (by rw [ByteArray.size_extract, solcFreePtrMem_size]; omega)
      (by
        rw [ByteArray.size_append, ByteArray.size_extract, solcFreePtrMem_size])
  rw [hrightTail]
  exact ByteArray.append_assoc

theorem balanceOfBaseSlotMem_extract32 :
    balanceOfBaseSlotMem.extract 32 balanceOfBaseSlotMem.size =
      UInt256.toByteArray (⟨0⟩ : UInt256) ++ solcFreePtrMem.extract 64 96 := by
  unfold balanceOfBaseSlotMem
  rw [write32_eq _ solcFreePtrMem 32 (by rw [toByteArray_size])
      (by rw [solcFreePtrMem_size]; omega)]
  have hzeroFull :
      (UInt256.toByteArray (⟨0⟩ : UInt256)).extract 0 32 =
        UInt256.toByteArray (⟨0⟩ : UInt256) := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray (⟨0⟩ : UInt256)).size ≤ 32
      rw [toByteArray_size])
  rw [hzeroFull, show 32 + 32 = 64 from rfl, solcFreePtrMem_size]
  have hrightTail :
      (solcFreePtrMem.extract 0 32 ++ UInt256.toByteArray (⟨0⟩ : UInt256) ++
          solcFreePtrMem.extract 64 96).extract 32
        (solcFreePtrMem.extract 0 32 ++ UInt256.toByteArray (⟨0⟩ : UInt256) ++
          solcFreePtrMem.extract 64 96).size =
      UInt256.toByteArray (⟨0⟩ : UInt256) ++ solcFreePtrMem.extract 64 96 := by
    rw [ByteArray.append_assoc]
    exact extract_append_right' _ _ _ _
      (by rw [ByteArray.size_extract, solcFreePtrMem_size]; omega)
      (by
        rw [ByteArray.size_append, ByteArray.size_extract, solcFreePtrMem_size])
  exact hrightTail

theorem balanceOfBaseSlotMem_extract64 :
    balanceOfBaseSlotMem.extract 64 balanceOfBaseSlotMem.size =
      solcFreePtrMem.extract 64 96 := by
  unfold balanceOfBaseSlotMem
  rw [write32_eq _ solcFreePtrMem 32 (by rw [toByteArray_size])
      (by rw [solcFreePtrMem_size]; omega)]
  have hzeroFull :
      (UInt256.toByteArray (⟨0⟩ : UInt256)).extract 0 32 =
        UInt256.toByteArray (⟨0⟩ : UInt256) := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray (⟨0⟩ : UInt256)).size ≤ 32
      rw [toByteArray_size])
  rw [hzeroFull, show 32 + 32 = 64 from rfl, solcFreePtrMem_size]
  exact extract_append_right' _ _ _ _
    (by
      rw [ByteArray.size_append, ByteArray.size_extract, solcFreePtrMem_size, toByteArray_size]
      omega)
    (by rw [ByteArray.size_append])

theorem balanceOfHashMem_writeOwner_self (owner : UInt256) :
    (UInt256.toByteArray owner).write 0 (balanceOfHashMem owner) 0 32 =
      balanceOfHashMem owner := by
  unfold balanceOfHashMem
  rw [write32_eq _ _ 0 (by rw [toByteArray_size])
      (by omega)]
  rw [write32_eq _ _ 0 (by rw [toByteArray_size])
      (by omega)]
  have hownerFull : (UInt256.toByteArray owner).extract 0 32 = UInt256.toByteArray owner := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray owner).size ≤ 32
      rw [toByteArray_size])
  have hbase0 : balanceOfBaseSlotMem.extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  rw [hownerFull, hbase0, ByteArray.empty_append]
  rw [show 0 + 32 = 32 from rfl, balanceOfBaseSlotMem_size]
  have hleftTail :
      (UInt256.toByteArray owner ++ balanceOfBaseSlotMem.extract 32 96).extract 32
          (UInt256.toByteArray owner ++ balanceOfBaseSlotMem.extract 32 96).size =
        balanceOfBaseSlotMem.extract 32 96 := by
    exact extract_append_right' (UInt256.toByteArray owner)
      (balanceOfBaseSlotMem.extract 32 96) 32
      (UInt256.toByteArray owner ++ balanceOfBaseSlotMem.extract 32 96).size
      (by rw [toByteArray_size])
      (by rw [ByteArray.size_append, toByteArray_size])
  have hleftZero :
      (UInt256.toByteArray owner ++ balanceOfBaseSlotMem.extract 32 96).extract 0 0 =
        ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  rw [hleftZero, ByteArray.empty_append, hleftTail]

theorem balanceOfHashMem_extract32 (owner : UInt256) :
    (balanceOfHashMem owner).extract 32 (balanceOfHashMem owner).size =
      balanceOfBaseSlotMem.extract 32 96 := by
  unfold balanceOfHashMem
  rw [write32_eq _ balanceOfBaseSlotMem 0 (by rw [toByteArray_size]) (by omega)]
  have hownerFull : (UInt256.toByteArray owner).extract 0 32 = UInt256.toByteArray owner := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray owner).size ≤ 32
      rw [toByteArray_size])
  have hbase0 : balanceOfBaseSlotMem.extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  rw [hownerFull, hbase0, ByteArray.empty_append, show 0 + 32 = 32 from rfl,
    balanceOfBaseSlotMem_size]
  exact extract_append_right' (UInt256.toByteArray owner)
    (balanceOfBaseSlotMem.extract 32 96) 32
    (UInt256.toByteArray owner ++ balanceOfBaseSlotMem.extract 32 96).size
    (by rw [toByteArray_size])
    (by rw [ByteArray.size_append, toByteArray_size])

theorem balanceOfHashMem_writeOwner (old owner : UInt256) :
    (UInt256.toByteArray owner).write 0 (balanceOfHashMem old) 0 32 =
      balanceOfHashMem owner := by
  rw [write32_eq _ _ 0 (by rw [toByteArray_size]) (by omega)]
  have hownerFull : (UInt256.toByteArray owner).extract 0 32 = UInt256.toByteArray owner := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray owner).size ≤ 32
      rw [toByteArray_size])
  have hhash0 : (balanceOfHashMem old).extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  rw [hownerFull, hhash0, ByteArray.empty_append]
  rw [show 0 + 32 = 32 from rfl, balanceOfHashMem_size]
  have htail : (balanceOfHashMem old).extract 32 96 =
      balanceOfBaseSlotMem.extract 32 96 := by
    simpa [balanceOfHashMem_size] using balanceOfHashMem_extract32 old
  rw [htail]
  unfold balanceOfHashMem
  rw [write32_eq _ balanceOfBaseSlotMem 0 (by rw [toByteArray_size]) (by omega)]
  have hbase0 : balanceOfBaseSlotMem.extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  rw [hownerFull, hbase0, ByteArray.empty_append, show 0 + 32 = 32 from rfl,
    balanceOfBaseSlotMem_size]

theorem balanceOfHashMem_writeSlot_self (owner : UInt256) :
    (UInt256.toByteArray (⟨0⟩ : UInt256)).write 0 (balanceOfHashMem owner) 32 32 =
      balanceOfHashMem owner := by
  unfold balanceOfHashMem
  rw [write32_eq _ balanceOfBaseSlotMem 0 (by rw [toByteArray_size])
      (by omega)]
  have hownerFull : (UInt256.toByteArray owner).extract 0 32 = UInt256.toByteArray owner := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray owner).size ≤ 32
      rw [toByteArray_size])
  have hbase0 : balanceOfBaseSlotMem.extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  rw [hownerFull, hbase0, ByteArray.empty_append]
  rw [balanceOfBaseSlotMem_size]
  rw [write32_eq _ _ 32 (by rw [toByteArray_size])
      (by
        rw [ByteArray.size_append, toByteArray_size, ByteArray.size_extract,
          balanceOfBaseSlotMem_size]
        omega)]
  have hleft0 :
      (UInt256.toByteArray owner ++ balanceOfBaseSlotMem.extract 32 96).extract 0 32 =
        UInt256.toByteArray owner := by
    rw [extract_append_left _ _ _ _ (by rw [toByteArray_size])]
    exact hownerFull
  have hleftTail :
      (UInt256.toByteArray owner ++ balanceOfBaseSlotMem.extract 32 96).extract 64
          (UInt256.toByteArray owner ++ balanceOfBaseSlotMem.extract 32 96).size =
        solcFreePtrMem.extract 64 96 := by
    rw [extract_append_right_window _ _ _ _ (by rw [toByteArray_size]; omega)]
    rw [ByteArray.size_append, toByteArray_size, ByteArray.size_extract, balanceOfBaseSlotMem_size]
    rw [extract_extract_BA,
      show 32 + (64 - 32) = 64 from rfl,
      show min (32 + (32 + (min 96 96 - 32) - 32)) 96 = 96 from rfl]
    simpa [balanceOfBaseSlotMem_size] using balanceOfBaseSlotMem_extract64
  have hzeroFull :
      (UInt256.toByteArray (⟨0⟩ : UInt256)).extract 0 32 =
        UInt256.toByteArray (⟨0⟩ : UInt256) := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray (⟨0⟩ : UInt256)).size ≤ 32
      rw [toByteArray_size])
  have hbase32 :
      balanceOfBaseSlotMem.extract 32 96 =
        UInt256.toByteArray (⟨0⟩ : UInt256) ++ solcFreePtrMem.extract 64 96 := by
    simpa [balanceOfBaseSlotMem_size] using balanceOfBaseSlotMem_extract32
  rw [show 0 + 32 = 32 from rfl, hleft0, hleftTail, hzeroFull, hbase32]
  exact ByteArray.append_assoc

end ERC20

namespace ERC20

/-! ## EVM trace for `transfer(address,uint256)` -/

/-- Wrapper pc 274 sets up calldata bounds for `transfer(address,uint256)` and jumps to the
    shared `(address,uint256)` tuple decoder at pc 1945. -/
theorem erc20TransferX_toDecoder {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨1945⟩
        [⟨4⟩, UInt256.ofNat I.calldata.size, ⟨295⟩, ⟨300⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd⟩ := hreach
  have rd' := erc20Blocks.erc20_block_274 (by rd_stack) rd
  simp only [rd_block] at rd'
  rw [uadd_word_usub_ofNat_word (c := UInt256.ofNat 4)
    (by rw [show (UInt256.ofNat 4).toNat = 4 from rfl]; exact hsz4) hsize] at rd'
  exact ⟨_, _, rd'⟩

theorem erc20TransferX_dec1874_to {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨1874⟩
        [⟨4⟩ + ⟨0⟩, UInt256.ofNat I.calldata.size, ⟨1980⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩,
          ⟨4⟩, UInt256.ofNat I.calldata.size, ⟨295⟩, ⟨300⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨0⟩ :=
    solcDecodeLenCheckOk_4_64 hsz68 hszhi hsize
  obtain ⟨k, C, rd⟩ := erc20TransferX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) (by omega) hsize hreach
  exact ⟨_, _, erc20Blocks.erc20_block_1967 (by rd_stack)
    (erc20Blocks.erc20_block_1945_taken (by rd_stack) (by erw [hslt]; decide) rd)⟩

/-- The `to` address decode (success): one application of the shared `RD.erc20DecodeAddrOk`
    routine. -/
theorem erc20TransferX_dec1980 {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨1980⟩
        [transferToWord I, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨4⟩, UInt256.ofNat I.calldata.size,
          ⟨295⟩, ⟨300⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd⟩ := erc20TransferX_dec1874_to
    (σ := σ) (A := A) (g := g) (sel := sel) hsz68 hsize hszhi hreach
  exact RD.erc20DecodeAddrOk rd hcanonTo (by jump_dest) (by evm_ov)

theorem erc20TransferX_dec1925_value {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨1925⟩
        [⟨4⟩ + ⟨32⟩, UInt256.ofNat I.calldata.size, ⟨1997⟩, ⟨32⟩, ⟨0⟩,
          transferToWord I, ⟨4⟩, UInt256.ofNat I.calldata.size, ⟨295⟩, ⟨300⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd⟩ := erc20TransferX_dec1980
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz68 hsize hszhi hcanonTo hreach
  exact ⟨_, _, erc20Blocks.erc20_block_1980 (by rd_stack) rd⟩

theorem erc20TransferX_dec1903_value {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨1903⟩
        [transferValueWord I, ⟨1939⟩, transferValueWord I, ⟨4⟩ + ⟨32⟩,
          UInt256.ofNat I.calldata.size, ⟨1997⟩, ⟨32⟩, ⟨0⟩, transferToWord I,
          ⟨4⟩, UInt256.ofNat I.calldata.size, ⟨295⟩, ⟨300⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd⟩ := erc20TransferX_dec1925_value
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz68 hsize hszhi hcanonTo hreach
  exact ⟨_, _, erc20Blocks.erc20_block_1925 (by rd_stack) rd⟩

open erc20Blocks in
theorem erc20TransferX_decoded {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨1365⟩
        [transferValueWord I, transferToWord I, ⟨300⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, r0⟩ := erc20TransferX_dec1903_value
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz68 hsize hszhi hcanonTo hreach
  have r1 := erc20_block_1903 (by rd_stack) r0
  have r2 := erc20_block_1894 (by rd_stack) (by jump_dest) r1
  have r3 := erc20_block_1912_taken (by rd_stack)
    (by erw [uInt256_eq_self (transferValueWord I)]; decide) r2
  have r4 := erc20_block_1922 (by rd_stack) (by jump_dest) r3
  have r5 := erc20_block_1939 (by rd_stack) (by jump_dest) r4
  have r6 := erc20_block_1997 (by rd_stack) (by jump_dest) r5
  exact ⟨_, _, erc20_block_295 (by rd_stack) r6⟩

/-- The address-mask cleanup of `msg.sender` (`AND` with the 160-bit mask) is the identity. -/
theorem transferSenderClean (I : ExecutionEnv) :
    UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975)
      (transferSenderWord I) = transferSenderWord I :=
  solcAddrMask_clean_left (approveOwnerWord_canonical I)

/-- The solc `balanceOf[owner]` hash: `owner` at `0x00` and base slot `0` at `0x20`, over the
    scratch memory of an earlier `balanceOf` hash. -/
theorem balanceOfHashMem_rehash (old owner : UInt256) :
    (⟨0⟩ : UInt256).toByteArray.write 0 (owner.toByteArray.write 0 (balanceOfHashMem old) 0 32)
      32 32 = balanceOfHashMem owner := by
  rw [balanceOfHashMem_writeOwner, balanceOfHashMem_writeSlot_self]

theorem transferFromBalanceWord_eq {σ A I} {g : Sat256} :
    (σ.get? I.codeOwner |>.option ⟨0⟩ fun ac => ac.storage.getD (transferSenderSlotI I) ⟨0⟩)
      = transferFromBalanceWord (initState σ g A I) := by
  simp [transferFromBalanceWord, transferSenderSlot, transferSenderSlotI, initState,
    Stele.EVM.storageLoad, State.lookupAccount, Account.lookupStorage]

theorem transferToBalanceWord_eq {σ A I} {g : Sat256} :
    ((sstoreAccountMap I.codeOwner σ (transferSenderSlotI I)
        (transferDebitWord (initState σ g A I) I)).get? I.codeOwner |>.option ⟨0⟩
        fun ac => ac.storage.getD (transferToSlot I) ⟨0⟩)
      = transferToBalanceWord (initState σ g A I) I := by
  simp [transferToBalanceWord, transferAfterDebitState, transferSenderSlot,
    transferSenderSlotI, initState, Stele.EVM.storageLoad, State.lookupAccount,
    Account.lookupStorage, storageStore_accountMap]

open erc20Blocks in
/-- The transfer body (pc 1365) loads `balanceOf[msg.sender]`, checks `value <= fromBalance` and
    jumps to the debit at pc 1493. -/
theorem erc20TransferX_afterRequire {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (henough : (transferValueWord I).toNat ≤
      (transferFromBalanceWord (initState σ g A I)).toNat)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ aw k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨1493⟩
        [⟨0⟩, transferValueWord I, transferToWord I, ⟨300⟩, sel]
        (balanceOfHashMem (transferSenderWord I)) aw ByteArray.empty σ k C := by
  obtain ⟨k, C, r0⟩ := erc20TransferX_decoded
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz68 hsize hszhi hcanonTo hreach
  have hm : (⟨0⟩ : UInt256).toByteArray.write 0
      ((transferSenderWord I).toByteArray.write 0 solcFreePtrMem 0 32) 32 32
      = balanceOfHashMem (transferSenderWord I) := transferBalanceOwnerMem_writeSlot _
  have hk : keccakWord ⟨0⟩ (UInt256.ofNat 64) (balanceOfHashMem (transferSenderWord I))
      = transferSenderSlotI I := transferSenderKeccakSlot I
  have hlt : UInt256.lt (transferFromBalanceWord (initState σ g A I))
      (transferValueWord I) = ⟨0⟩ := ult_zero henough
  obtain ⟨_, _, r1⟩ := erc20_block_1365_taken (by rd_stack)
    (by simp only [erc20_lit0, erc20_lit32', erc20_lit64, transferSenderClean, hm, hk,
          transferFromBalanceWord_eq (A := A) (g := g), hlt]; decide) r0
  exact ⟨_, _, _, r1.erc20Cast rfl
    (by simp only [rd_block, erc20_lit0, erc20_lit32', transferSenderClean, hm]) rfl⟩

open erc20Blocks in
theorem erc20TransferX_insufficient {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (hlt : (transferFromBalanceWord (initState σ g A I)).toNat <
      (transferValueWord I).toNat)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc20Bytecode g (initState σ g A I) := by
  obtain ⟨k, C, r0⟩ := erc20TransferX_decoded
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz68 hsize hszhi hcanonTo hreach
  have hm : (⟨0⟩ : UInt256).toByteArray.write 0
      ((transferSenderWord I).toByteArray.write 0 solcFreePtrMem 0 32) 32 32
      = balanceOfHashMem (transferSenderWord I) := transferBalanceOwnerMem_writeSlot _
  have hk : keccakWord ⟨0⟩ (UInt256.ofNat 64) (balanceOfHashMem (transferSenderWord I))
      = transferSenderSlotI I := transferSenderKeccakSlot I
  have hltw : UInt256.lt (transferFromBalanceWord (initState σ g A I))
      (transferValueWord I) = ⟨1⟩ := ult_one hlt
  -- `require` fails: the `Error(string)` revert
  obtain ⟨_, _, r1⟩ := erc20_block_1365_fallthrough (by rd_stack)
    (by simp only [erc20_lit0, erc20_lit32', erc20_lit64, transferSenderClean, hm, hk,
          transferFromBalanceWord_eq (A := A) (g := g), hltw]; decide) r0
  obtain ⟨_, _, _, _, _, r2⟩ := erc20ErrorInsufficientBalance (by simp [rd_block]) (by jump_dest)
    (erc20_block_1435 (by rd_stack) r1)
  exact erc20_block_1484 (by rd_stack) r2

open erc20Blocks in
/-- After the checked subtraction `fromBalance - value`, at the sender-debit `SSTORE` block. -/
theorem erc20TransferX_afterSub {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (henough : (transferValueWord I).toNat ≤
      (transferFromBalanceWord (initState σ g A I)).toNat)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ aw k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨1568⟩
        [transferDebitWord (initState σ g A I) I, ⟨0⟩, transferSenderSlotI I,
          transferValueWord I, ⟨0⟩, transferValueWord I, transferToWord I, ⟨300⟩, sel]
        (balanceOfHashMem (transferSenderWord I)) aw ByteArray.empty σ k C := by
  obtain ⟨_, _, _, r0⟩ := erc20TransferX_afterRequire
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz68 hsize hszhi hcanonTo henough hreach
  have hk : keccakWord ⟨0⟩ (UInt256.ofNat 64) (balanceOfHashMem (transferSenderWord I))
      = transferSenderSlotI I := transferSenderKeccakSlot I
  obtain ⟨_, _, r1⟩ := erc20_block_1493 (by rd_stack) r0
  have r1 := r1.erc20Cast
    (stk' := [transferFromBalanceWord (initState σ g A I), transferValueWord I, ⟨1568⟩, ⟨0⟩,
      transferSenderSlotI I, transferValueWord I, ⟨0⟩, transferValueWord I, transferToWord I,
      ⟨300⟩, sel])
    (mem' := balanceOfHashMem (transferSenderWord I))
    (by simp only [rd_block, erc20_lit0, erc20_lit32', erc20_lit64, transferSenderClean,
          balanceOfHashMem_rehash, hk, transferFromBalanceWord_eq (A := A) (g := g)]; rfl)
    (by simp only [rd_block, erc20_lit0, erc20_lit32', transferSenderClean,
          balanceOfHashMem_rehash]) rfl
  obtain ⟨_, _, r2⟩ := erc20CheckedSub r1 henough (by jump_dest) (by simp)
  have hdebit :
      UInt256.sub (transferFromBalanceWord (initState σ g A I))
          (transferValueWord I) =
        transferDebitWord (initState σ g A I) I := by
    apply u256_inj
    rw [usub_toNat henough]
    unfold transferDebitWord
    rw [ulit_toNat' _ (lt_of_le_of_lt
      (Nat.sub_le (transferFromBalanceWord (initState σ g A I)).toNat
        (transferValueWord I).toNat)
      (transferFromBalanceWord (initState σ g A I)).val.isLt)]
  rw [hdebit] at r2
  exact ⟨_, _, _, r2⟩

/-- The transfer sender-debit block (pc 1568) up to its `SSTORE`, which halts in static mode:
    the first steps of the generated summary `erc20_block_1568`, ending in `RD.sstoreStatic`. -/
theorem erc20TransferStatic1568 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hperm : ee.perm = false)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1568)
      (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C) :
    RDstatic fork erc20Bytecode g s0 := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 1568) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  exact RD.sstoreStatic r6 hperm d6.head (by evm_ov)

/-- In static mode the run halts at the sender-debit `SSTORE`. -/
theorem erc20TransferX_static {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hpf : I.perm = false)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (henough : (transferValueWord I).toNat ≤
      (transferFromBalanceWord (initState σ g A I)).toNat)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDstatic fork erc20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, _, r0⟩ := erc20TransferX_afterSub
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz68 hsize hszhi hcanonTo henough hreach
  exact erc20TransferStatic1568 (by rd_stack) hpf r0

open erc20Blocks in
/-- The sender debit is stored, `balanceOf[to]` is loaded and the checked addition is entered. -/
theorem erc20TransferX_toAdd {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hperm : I.perm = true)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (henough : (transferValueWord I).toNat ≤
      (transferFromBalanceWord (initState σ g A I)).toNat)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ aw k C, RD fork erc20Bytecode I g (initState σ g A I) (UInt256.ofNat 2603)
        [transferToBalanceWord (initState σ g A I) I, transferValueWord I, ⟨1650⟩, ⟨0⟩,
          transferToSlot I, transferValueWord I, ⟨0⟩, transferValueWord I, transferToWord I,
          ⟨300⟩, sel]
        (balanceOfHashMem (transferToWord I)) aw ByteArray.empty
        (sstoreAccountMap I.codeOwner σ (transferSenderSlotI I)
          (transferDebitWord (initState σ g A I) I)) k C := by
  obtain ⟨_, _, _, r0⟩ := erc20TransferX_afterSub
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz68 hsize hszhi hcanonTo henough hreach
  have htoClean : UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975)
      (transferToWord I) = transferToWord I := solcAddrMask_clean_left hcanonTo
  have hk : keccakWord ⟨0⟩ (UInt256.ofNat 64) (balanceOfHashMem (transferToWord I))
      = transferToSlot I := transferToKeccakSlot I hcanonTo
  obtain ⟨_, _, r1⟩ := erc20_block_1568 (by rd_stack) hperm r0
  exact ⟨_, _, _, r1.erc20Cast
    (by simp only [rd_block, erc20_lit0, erc20_lit32', erc20_lit64, htoClean,
          balanceOfHashMem_rehash, hk, transferToBalanceWord_eq (A := A) (g := g)]; rfl)
    (by simp only [rd_block, erc20_lit0, erc20_lit32', htoClean, balanceOfHashMem_rehash]) rfl⟩

theorem erc20TransferX_afterCredit {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hperm : I.perm = true)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (henough : (transferValueWord I).toNat ≤
      (transferFromBalanceWord (initState σ g A I)).toNat)
    (hfit : transferNewToNat (initState σ g A I) I < UInt256.size)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ aw k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨1650⟩
        [transferNewToWord (initState σ g A I) I, ⟨0⟩, transferToSlot I, transferValueWord I,
          ⟨0⟩, transferValueWord I, transferToWord I, ⟨300⟩, sel]
        (balanceOfHashMem (transferToWord I)) aw ByteArray.empty
        (sstoreAccountMap I.codeOwner σ (transferSenderSlotI I)
          (transferDebitWord (initState σ g A I) I)) k C := by
  obtain ⟨_, _, _, r0⟩ := erc20TransferX_toAdd
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz68 hsize hszhi hperm hcanonTo henough hreach
  obtain ⟨_, _, r1⟩ := erc20CheckedAdd r0 (by simpa [transferNewToNat] using hfit)
    (by jump_dest) (by simp)
  have hnew :
      transferToBalanceWord (initState σ g A I) I + transferValueWord I =
        transferNewToWord (initState σ g A I) I := by
    apply u256_inj
    rw [uadd_toNat, Nat.mod_eq_of_lt (by simpa [transferNewToNat] using hfit)]
    unfold transferNewToWord
    rw [ulit_toNat' _ hfit]
    rfl
  rw [hnew] at r1
  exact ⟨_, _, _, r1⟩

theorem erc20TransferX_overflow {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hperm : I.perm = true)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (henough : (transferValueWord I).toNat ≤
      (transferFromBalanceWord (initState σ g A I)).toNat)
    (hover : UInt256.size ≤ transferNewToNat (initState σ g A I) I)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, _, r0⟩ := erc20TransferX_toAdd
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz68 hsize hszhi hperm hcanonTo henough hreach
  exact erc20CheckedAdd_overflow r0 (by simpa [transferNewToNat] using hover) (by simp)

open erc20Blocks in
theorem erc20X_transfer {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hperm : I.perm = true)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (henough : (transferValueWord I).toNat ≤
      (transferFromBalanceWord (initState σ g A I)).toNat)
    (hfit : transferNewToNat (initState σ g A I) I < UInt256.size)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork erc20Bytecode g (initState σ g A I)
      (sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner σ (transferSenderSlotI I)
          (transferDebitWord (initState σ g A I) I))
        (transferToSlot I) (transferNewToWord (initState σ g A I) I))
      (UInt256.toByteArray (⟨1⟩ : UInt256)) := by
  obtain ⟨_, _, _, r0⟩ := erc20TransferX_afterCredit
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz68 hsize hszhi hperm hcanonTo henough hfit hreach
  have htoClean : UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975)
      (transferToWord I) = transferToWord I := solcAddrMask_clean_left hcanonTo
  have hml : memLoad (UInt256.ofNat 64) (balanceOfHashMem (transferToWord I)) = ⟨128⟩ :=
    memLoad64_of_read (by rw [balanceOfHashMem_size]; decide) (balanceOfHashMem_read64 _)
  obtain ⟨_, _, r1⟩ := erc20_block_1650 (by rd_stack) hperm r0
  have r1 := r1.erc20Cast
    (stk' := [⟨128⟩, transferValueWord I, ⟨1750⟩, transferTransferTopic, transferSenderWord I,
      transferToWord I, ⟨0⟩, transferValueWord I, transferToWord I, ⟨300⟩, sel])
    (by simp only [rd_block, hml, transferSenderClean, htoClean]; rfl) rfl rfl
  obtain ⟨_, _, _, r2⟩ := erc20EncodeUint256 r1 (by jump_dest) (by simp)
  have r3 := erc20_block_1750 (by rd_stack) hperm (by jump_dest) r2
  have r4 := erc20_block_300 (by rd_stack) r3
  obtain ⟨_, _, _, r5⟩ := erc20EncodeBool r4 (by jump_dest) (by simp)
  have r6 := erc20_block_313 (by rd_stack) r5
  have hw2 := erc20Write128 (transferValueWord I) (⟨128⟩ + ⟨0⟩) (by decide)
    (Or.inl (balanceOfHashMem_size (transferToWord I))) (balanceOfHashMem_read64 _)
  rw [memLoad64_of_read (by omega) hw2.2.1] at r6
  have hw3 := erc20Write128 (UInt256.isZero (UInt256.isZero (UInt256.ofNat 1))) (⟨128⟩ + ⟨0⟩)
    (by decide) (Or.inr hw2.1) hw2.2.1
  rw [erc20ReturnData _ hw3.1 hw3.2.1 hw3.2.2,
    show UInt256.isZero (UInt256.isZero (UInt256.ofNat 1)) = ⟨1⟩ from by decide] at r6
  exact r6

theorem erc20TransferX_shortarg {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 68)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc20Bytecode g (initState σ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨1⟩ :=
    solcDecodeLenCheckShort_4_64 hsz4 hshort hsize
  obtain ⟨k, C, rd⟩ := erc20TransferX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) hsz4 hsize hreach
  exact erc20Blocks.erc20_block_1800 (by rd_stack) (erc20Blocks.erc20_block_1959 (by rd_stack)
    (erc20Blocks.erc20_block_1945_fallthrough (by rd_stack) (by erw [hslt]; decide) rd))

theorem erc20TransferX_hugearg {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc20Bytecode g (initState σ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨1⟩ :=
    solcDecodeLenCheckHuge_4_64 hbig hsize
  obtain ⟨k, C, rd⟩ := erc20TransferX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) hsz4 hsize hreach
  exact erc20Blocks.erc20_block_1800 (by rd_stack) (erc20Blocks.erc20_block_1959 (by rd_stack)
    (erc20Blocks.erc20_block_1945_fallthrough (by rd_stack) (by erw [hslt]; decide) rd))

theorem erc20TransferX_noncanon_to {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hnc : UInt256.eq (transferToWord I)
      (UInt256.land (transferToWord I) erc20AddrMask) = ⟨0⟩)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc20Bytecode g (initState σ g A I) := by
  obtain ⟨k, C, rd⟩ := erc20TransferX_dec1874_to
    (σ := σ) (A := A) (g := g) (sel := sel) hsz68 hsize hszhi hreach
  exact RD.erc20DecodeAddrRevert rd hnc (by evm_ov)

theorem erc20TransferSelector_size {I : ExecutionEnv}
    (hsel : ((⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem erc20Dispatch_transfer {cd : ByteArray}
    (hsel : ((⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg erc20Contract cd = some transferTransition := by
  refine dispatchMsg_eq_some_of_split
    (pre := [])
    (post := [approveTransition, transferFromTransition, balanceOfTransition,
      allowanceTransition, totalSupplyTransition])
    rfl rfl ?_ (by rw [selectorOf, erc20TransferSelectorBytes]; exact hsel)
  intro t ht
  simp at ht

theorem erc20TransferBodyCore
    {σ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = erc20Bytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD fork erc20Bytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork erc20Config erc20Contract
      σ g A I := by
  have hsz4 := erc20TransferSelector_size hsel
  have hd := erc20Dispatch_transfer (cd := I.calldata) hsel
  let evmS := initState σ (Sat256.ofUInt256 g) A I
  by_cases hsz68 : 68 ≤ I.calldata.size
  · by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · by_cases hcanonTo : (transferToWord I).toNat < EVM.addressModulus
      · have hdec := erc20Decode_transfer_ok (I := I) hsz68 hbig hcanonTo
        by_cases henough : (transferValueWord I).toNat ≤
            (transferFromBalanceWord
              (initState σ (Sat256.ofUInt256 g) A I)).toNat
        · by_cases hperm : I.perm = true
          swap
          · -- static mode: both sides halt at the sender debit
            have hpf : I.perm = false := by simpa using hperm
            have hbody := erc20TransferBodyStatic (fork := fork) evmS I
              (by simp only [evmS, initState]; exact hwv) (by simpa [evmS] using henough)
              (by simp only [evmS, initState]; exact hpf)
            exact (erc20TransferX_static (g := Sat256.ofUInt256 g)
                hsz68 hsize hbig hpf hcanonTo henough hreach)
              |>.reEquivStaticHalt hcode hd hdec hbody
          by_cases hfit :
            transferNewToNat
                (initState σ (Sat256.ofUInt256 g) A I) I <
              UInt256.size
          · have henoughS :
                (transferValueWord I).toNat ≤ (transferFromBalanceWord evmS).toNat := by
              simpa [evmS] using henough
            have hbody := erc20TransferBodyReturns (fork := fork) (hperm := hperm) evmS I
              (by simp only [evmS, initState]; exact hwv) henoughS
              (by simpa [evmS] using hfit)
            exact (erc20X_transfer (g := Sat256.ofUInt256 g)
                hsz68 hsize hbig hperm hcanonTo henough hfit hreach)
              |>.reEquivExecutionGen hcode hd hdec hbody
                (by simp [evmS, initState, transferPostState, transferAfterDebitState,
                  transferSenderSlot, transferSenderSlotI, storageStore_accountMap])
                (returnEquiv_of_encode boolTrueReturnEncoding)
          · have hover :
              UInt256.size ≤
                transferNewToNat
                  (initState σ (Sat256.ofUInt256 g) A I) I := by
              omega
            have henoughS :
                (transferValueWord I).toNat ≤ (transferFromBalanceWord evmS).toNat := by
              simpa [evmS] using henough
            have hbody := erc20TransferBodyReverts_overflow (fork := fork) (hperm := hperm) evmS I
              (by simp only [evmS, initState]; exact hwv) henoughS
              (by simpa [evmS] using hover)
            exact (erc20TransferX_overflow (g := Sat256.ofUInt256 g)
                hsz68 hsize hbig hperm hcanonTo henough hover hreach)
              |>.reEquivExecutionRevert hcode hd hdec hbody
        · have hlt :
            (transferFromBalanceWord
                (initState σ (Sat256.ofUInt256 g) A I)).toNat <
              (transferValueWord I).toNat := by
            omega
          have hltS : (transferFromBalanceWord evmS).toNat < (transferValueWord I).toNat := by
            simpa [evmS] using hlt
          have hbody := erc20TransferBodyReverts_insufficient (fork := fork) evmS I
            (by simp only [evmS, initState]; exact hwv) hltS
          exact (erc20TransferX_insufficient (g := Sat256.ofUInt256 g)
              hsz68 hsize hbig hcanonTo hlt hreach)
            |>.reEquivExecutionRevert hcode hd hdec hbody
      · have hdec := erc20Decode_transfer_none_noncanon (I := I) hsz68 hbig hcanonTo
        have hnc : UInt256.eq (transferToWord I)
            (UInt256.land (transferToWord I) erc20AddrMask) = ⟨0⟩ :=
          uInt256_eq_zero_of_ne (fun he => hcanonTo (solcAddrCanonical_of_clean he))
        exact (erc20TransferX_noncanon_to (g := Sat256.ofUInt256 g)
            hsz68 hsize hbig hnc hreach)
          |>.reEquivDecodingFailed hcode hd hdec
    · have hbigge : 2 ^ 255 + 4 ≤ I.calldata.size := by omega
      have hdec := erc20Decode_transfer_none_huge (I := I) hbigge
      exact (erc20TransferX_hugearg (g := Sat256.ofUInt256 g) hsz4 hsize hbigge hreach)
        |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 68 := by omega
    have hdec := erc20Decode_transfer_none_short (I := I) hsz4 hshort
    exact (erc20TransferX_shortarg (g := Sat256.ofUInt256 g) hsz4 hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hd hdec

end ERC20
