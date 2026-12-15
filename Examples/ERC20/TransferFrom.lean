import Reasoning.ABIComposite
import Examples.ERC20.Transfer

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 2000000

namespace ERC20

/-! ## Source-level body for `transferFrom(address,address,uint256)` -/

/-- The raw ABI word for `transferFrom`'s `from` argument. -/
abbrev transferFromFromWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨0⟩ : UInt256).toNat 32)

/-- The raw ABI word for `transferFrom`'s `to` argument. -/
abbrev transferFromToWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨32⟩ : UInt256).toNat 32)

/-- The raw ABI word for `transferFrom`'s `value` argument. -/
abbrev transferFromValueWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨64⟩ : UInt256).toNat 32)

abbrev transferFromFromValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (transferFromFromWord I).toNat)

abbrev transferFromToValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (transferFromToWord I).toNat)

abbrev transferFromValueValue (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (transferFromValueWord I).toNat)

abbrev transferFromStore (I : ExecutionEnv) : Store :=
  (((∅ : Store).insert "from" (transferFromFromValue I)).insert "to"
    (transferFromToValue I)).insert "value" (transferFromValueValue I)

def transferFromAllowanceSlot (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  erc20AllowanceSlot
    (.address (AccountAddress.ofNat (transferFromFromWord I).toNat))
    (.address evm.executionEnv.source)

def transferFromAllowanceSlotI (I : ExecutionEnv) : UInt256 :=
  erc20AllowanceSlot
    (.address (AccountAddress.ofNat (transferFromFromWord I).toNat))
    (.address I.source)

def transferFromCurrentAllowanceWord (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (transferFromAllowanceSlot evm I)

abbrev transferFromCurrentAllowanceValue (evm : EVM.State) (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (transferFromCurrentAllowanceWord evm I).toNat)

abbrev transferFromStoreCurrentAllowance (evm : EVM.State) (I : ExecutionEnv) : Store :=
  (transferFromStore I).insert "currentAllowance" (transferFromCurrentAllowanceValue evm I)

def transferFromFromSlot (I : ExecutionEnv) : UInt256 :=
  erc20BalanceOfSlot (.address (AccountAddress.ofNat (transferFromFromWord I).toNat))

def transferFromFromBalanceWord (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (transferFromFromSlot I)

abbrev transferFromFromBalanceValue (evm : EVM.State) (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (transferFromFromBalanceWord evm I).toNat)

abbrev transferFromStoreFromBalance (evm : EVM.State) (I : ExecutionEnv) : Store :=
  transferFromStoreCurrentAllowance evm I

def transferFromAllowanceDebitWord (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat
    ((transferFromCurrentAllowanceWord evm I).toNat - (transferFromValueWord I).toNat)

def transferFromBalanceDebitWord (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat
    ((transferFromFromBalanceWord evm I).toNat - (transferFromValueWord I).toNat)

def transferFromAfterAllowanceState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner (transferFromAllowanceSlot evm I)
    (transferFromAllowanceDebitWord evm I)

theorem transferFromAfterAllowance_codeOwner (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromAfterAllowanceState evm I).executionEnv.codeOwner =
      evm.executionEnv.codeOwner := by
  simp only [transferFromAfterAllowanceState, Stele.EVM.storageStore, State.lookupAccount]
  cases evm.accountMap.get? evm.executionEnv.codeOwner with
  | none => rfl
  | some acc => simp only [Option.option, State.setAccount, Account.updateStorage]

def transferFromAfterBalanceState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  Stele.EVM.storageStore (transferFromAfterAllowanceState evm I) evm.executionEnv.codeOwner
    (transferFromFromSlot I)
    (transferFromBalanceDebitWord (transferFromAfterAllowanceState evm I) I)

theorem transferFromAfterBalance_codeOwner (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromAfterBalanceState evm I).executionEnv.codeOwner =
      evm.executionEnv.codeOwner := by
  simp only [transferFromAfterBalanceState, Stele.EVM.storageStore, State.lookupAccount]
  cases (transferFromAfterAllowanceState evm I).accountMap.get? evm.executionEnv.codeOwner with
  | none => exact transferFromAfterAllowance_codeOwner evm I
  | some acc =>
      simp only [Option.option, State.setAccount, Account.updateStorage,
        transferFromAfterAllowance_codeOwner]

def transferFromToSlot (I : ExecutionEnv) : UInt256 :=
  erc20BalanceOfSlot (.address (AccountAddress.ofNat (transferFromToWord I).toNat))

def transferFromToBalanceWord (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  Stele.EVM.storageLoad (transferFromAfterBalanceState evm I) evm.executionEnv.codeOwner
    (transferFromToSlot I)

abbrev transferFromToBalanceValue (evm : EVM.State) (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (transferFromToBalanceWord evm I).toNat)

abbrev transferFromStoreToBalance (evm : EVM.State) (I : ExecutionEnv) : Store :=
  transferFromStoreCurrentAllowance evm I

def transferFromNewToNat (evm : EVM.State) (I : ExecutionEnv) : ℕ :=
  (transferFromToBalanceWord evm I).toNat + (transferFromValueWord I).toNat

def transferFromNewToWord (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat (transferFromNewToNat evm I)

abbrev transferFromNewToValue (evm : EVM.State) (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (transferFromNewToNat evm I))

abbrev transferFromStoreNewToBalance (evm : EVM.State) (I : ExecutionEnv) : Store :=
  transferFromStoreCurrentAllowance evm I

def transferFromPostState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  Stele.EVM.storageStore (transferFromAfterBalanceState evm I) evm.executionEnv.codeOwner
    (transferFromToSlot I) (transferFromNewToWord evm I)

theorem transferFromNewToWord_toNat (evm : EVM.State) (I : ExecutionEnv)
    (hfit : transferFromNewToNat evm I < UInt256.size) :
    (transferFromNewToWord evm I).toNat = transferFromNewToNat evm I := by
  unfold transferFromNewToWord
  exact ulit_toNat' _ hfit

theorem erc20Decode_transferFrom_ok {I : ExecutionEnv}
    (hsz100 : 100 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus) :
    decodeCalldata (transferFromTransition.params.map Param.name)
      (transitionSignature transferFromTransition).paramTypes I.calldata =
        some (transferFromStore I) := by
  show decodeCalldata ["from", "to", "value"] [addr, addr, uint256] I.calldata = _
  simpa [addr, uint256, abiUInt256, transferFromStore, transferFromFromValue,
    transferFromToValue, transferFromValueValue, transferFromFromWord, transferFromToWord,
    transferFromValueWord, calldataWord]
    using! decodeCalldata_address_address_uint256_ok
      (cd := I.calldata) (x := "from") (y := "to") (z := "value")
      hsz100 hbig hcanonFrom hcanonTo

theorem erc20Decode_transferFrom_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 100) :
    decodeCalldata (transferFromTransition.params.map Param.name)
      (transitionSignature transferFromTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["from", "to", "value"] [addr, addr, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256]
    using! decodeCalldata_address_address_uint256_none_short
      (cd := I.calldata) (x := "from") (y := "to") (z := "value") hsz4 hshort

theorem erc20Decode_transferFrom_none_noncanon_from {I : ExecutionEnv}
    (hsz100 : 100 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hnc : ¬ (transferFromFromWord I).toNat < EVM.addressModulus) :
    decodeCalldata (transferFromTransition.params.map Param.name)
      (transitionSignature transferFromTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["from", "to", "value"] [addr, addr, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256, calldataWord, transferFromFromWord]
    using! decodeCalldata_address_address_uint256_none_noncanon0
      (cd := I.calldata) (x := "from") (y := "to") (z := "value")
      hsz100 hbig hnc

theorem erc20Decode_transferFrom_none_noncanon_to {I : ExecutionEnv}
    (hsz100 : 100 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hnc : ¬ (transferFromToWord I).toNat < EVM.addressModulus) :
    decodeCalldata (transferFromTransition.params.map Param.name)
      (transitionSignature transferFromTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["from", "to", "value"] [addr, addr, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256, calldataWord, transferFromFromWord, transferFromToWord]
    using! decodeCalldata_address_address_uint256_none_noncanon1
      (cd := I.calldata) (x := "from") (y := "to") (z := "value")
      hsz100 hbig hcanonFrom hnc

theorem erc20Decode_transferFrom_none_huge {I : ExecutionEnv}
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (transferFromTransition.params.map Param.name)
      (transitionSignature transferFromTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["from", "to", "value"] [addr, addr, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256]
    using! decodeCalldata_address_address_uint256_none_huge
      (cd := I.calldata) (x := "from") (y := "to") (z := "value") hbig

theorem transferFromStore_from (I : ExecutionEnv) :
    (transferFromStore I).get? "from" = some (transferFromFromValue I) := by
  rw [transferFromStore, store_get_ne _ _ (by decide), store_get_ne _ _ (by decide),
    store_get_self]

theorem transferFromStore_to (I : ExecutionEnv) :
    (transferFromStore I).get? "to" = some (transferFromToValue I) := by
  rw [transferFromStore, store_get_ne _ _ (by decide), store_get_self]

theorem transferFromStore_value (I : ExecutionEnv) :
    (transferFromStore I).get? "value" = some (transferFromValueValue I) := by
  rw [transferFromStore, store_get_self]

theorem transferFromStore_allowance (I : ExecutionEnv) :
    (transferFromStore I).get? "allowance" = none := by
  rw [transferFromStore, store_get_ne _ _ (by decide), store_get_ne _ _ (by decide),
    store_get_ne _ _ (by decide)]
  simp

theorem transferFromStore_balanceOf (I : ExecutionEnv) :
    (transferFromStore I).get? "balanceOf" = none := by
  rw [transferFromStore, store_get_ne _ _ (by decide), store_get_ne _ _ (by decide),
    store_get_ne _ _ (by decide)]
  simp

theorem transferFromStoreCurrentAllowance_currentAllowance (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreCurrentAllowance evm I).get? "currentAllowance" =
      some (transferFromCurrentAllowanceValue evm I) := by
  rw [transferFromStoreCurrentAllowance, store_get_self]

theorem transferFromStoreCurrentAllowance_value (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreCurrentAllowance evm I).get? "value" =
      some (transferFromValueValue I) := by
  rw [transferFromStoreCurrentAllowance, store_get_ne _ _ (by decide), transferFromStore_value]

theorem transferFromStoreCurrentAllowance_from (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreCurrentAllowance evm I).get? "from" =
      some (transferFromFromValue I) := by
  rw [transferFromStoreCurrentAllowance, store_get_ne _ _ (by decide), transferFromStore_from]

theorem transferFromStoreCurrentAllowance_to (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreCurrentAllowance evm I).get? "to" = some (transferFromToValue I) := by
  rw [transferFromStoreCurrentAllowance, store_get_ne _ _ (by decide), transferFromStore_to]

theorem transferFromStoreCurrentAllowance_allowance (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreCurrentAllowance evm I).get? "allowance" = none := by
  rw [transferFromStoreCurrentAllowance, store_get_ne _ _ (by decide),
    transferFromStore_allowance]

theorem transferFromStoreFromBalance_currentAllowance (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreFromBalance evm I).get? "currentAllowance" =
      some (transferFromCurrentAllowanceValue evm I) := by
  exact transferFromStoreCurrentAllowance_currentAllowance evm I

theorem transferFromStoreFromBalance_value (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreFromBalance evm I).get? "value" =
      some (transferFromValueValue I) := by
  exact transferFromStoreCurrentAllowance_value evm I

theorem transferFromStoreFromBalance_from (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreFromBalance evm I).get? "from" =
      some (transferFromFromValue I) := by
  exact transferFromStoreCurrentAllowance_from evm I

theorem transferFromStoreFromBalance_to (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreFromBalance evm I).get? "to" = some (transferFromToValue I) := by
  exact transferFromStoreCurrentAllowance_to evm I

theorem transferFromStoreFromBalance_allowance (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreFromBalance evm I).get? "allowance" = none := by
  exact transferFromStoreCurrentAllowance_allowance evm I

theorem transferFromStoreFromBalance_balanceOf (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreFromBalance evm I).get? "balanceOf" = none := by
  rw [transferFromStoreFromBalance, transferFromStoreCurrentAllowance, store_get_ne _ _ (by decide),
    transferFromStore_balanceOf]

theorem transferFromStoreToBalance_value (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreToBalance evm I).get? "value" =
      some (transferFromValueValue I) := by
  exact transferFromStoreCurrentAllowance_value evm I

theorem transferFromStoreToBalance_to (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreToBalance evm I).get? "to" =
      some (transferFromToValue I) := by
  exact transferFromStoreCurrentAllowance_to evm I

theorem transferFromStoreToBalance_balanceOf (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreToBalance evm I).get? "balanceOf" = none := by
  rw [transferFromStoreToBalance, transferFromStoreCurrentAllowance, store_get_ne _ _ (by decide),
    transferFromStore_balanceOf]

theorem transferFromStoreNewToBalance_to (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreNewToBalance evm I).get? "to" =
      some (transferFromToValue I) := by
  exact transferFromStoreCurrentAllowance_to evm I

theorem transferFromStoreNewToBalance_from (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreNewToBalance evm I).get? "from" =
      some (transferFromFromValue I) := by
  exact transferFromStoreCurrentAllowance_from evm I

theorem transferFromStoreNewToBalance_value (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreNewToBalance evm I).get? "value" =
      some (transferFromValueValue I) := by
  exact transferFromStoreCurrentAllowance_value evm I

theorem transferFromStoreNewToBalance_balanceOf (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreNewToBalance evm I).get? "balanceOf" = none := by
  rw [transferFromStoreNewToBalance, transferFromStoreCurrentAllowance,
    store_get_ne _ _ (by decide),
    transferFromStore_balanceOf]

theorem evalExpr_transferFrom_from (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config { contract := erc20Contract, locals := transferFromStore I } evm
      (.var "from") = .ok (transferFromFromValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferFromStore_from]

theorem evalExpr_transferFrom_from_currentAllowance
    (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferFromStoreCurrentAllowance evm I } evm'
      (.var "from") = .ok (transferFromFromValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferFromStoreCurrentAllowance_from]

theorem evalExpr_transferFrom_from_fromBalance
    (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I } evm'
      (.var "from") = .ok (transferFromFromValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferFromStoreFromBalance_from]

theorem evalExpr_transferFrom_to_fromBalance
    (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I } evm'
      (.var "to") = .ok (transferFromToValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferFromStoreFromBalance_to]

theorem evalExpr_transferFrom_to_newToBalance
    (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferFromStoreNewToBalance evm I } evm'
      (.var "to") = .ok (transferFromToValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferFromStoreNewToBalance_to]

theorem evalExpr_transferFrom_value (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config { contract := erc20Contract, locals := transferFromStore I } evm
      (.var "value") = .ok (transferFromValueValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferFromStore_value]

theorem evalExpr_transferFrom_value_fromBalance
    (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I } evm'
      (.var "value") = .ok (transferFromValueValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferFromStoreFromBalance_value]

def transferFromAllowanceEvaledRef (evm : EVM.State) (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "allowance",
    steps := [.mindex (.address (AccountAddress.ofNat (transferFromFromWord I).toNat)),
      .mindex (.address evm.executionEnv.source)] }

theorem evalStorageRef_transferFrom_allowance (evm : EVM.State) (I : ExecutionEnv) :
    evalStorageRef erc20Config { contract := erc20Contract, locals := transferFromStore I } evm
      (allowanceRef (.var "from") sender) =
        .ok (transferFromAllowanceEvaledRef evm I) := by
  simp [evalStorageRef, evalStorageRefStep, allowanceRef, sender, envValue, evalExpr?,
    transferFromAllowanceEvaledRef, transferFromFromValue, valueToKey?, EvalResult.seqList,
    EvalResult.bind, EvalResult.ofOption, bind, pure, evalExpr_transferFrom_from]

theorem evalExpr_transferFrom_currentAllowance (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config { contract := erc20Contract, locals := transferFromStore I } evm
      (.storage (allowanceRef (.var "from") sender)) =
        .ok (transferFromCurrentAllowanceValue evm I) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int)
    (hbase := by simpa [allowanceRef] using transferFromStore_allowance I)
    (her := evalStorageRef_transferFrom_allowance evm I)
    (hty := by simp [storageTypeAt?, transferFromAllowanceEvaledRef, erc20Contract,
      erc20StorageDecls, uint256Storage, storageTypeStep?])
    (hloc := erc20Config_storage_allowance
      (.address (AccountAddress.ofNat (transferFromFromWord I).toNat))
      (.address evm.executionEnv.source))]
  simp [show erc20Uint256Loc = uint256Loc from rfl, transferFromAllowanceEvaledRef,
    transferFromAllowanceSlot,
    transferFromCurrentAllowanceWord, storageLocLoad_uint256]

theorem evalExpr_transferFrom_require_allowance_true (evm : EVM.State) (I : ExecutionEnv)
    (henough : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord evm I).toNat) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferFromStoreCurrentAllowance evm I } evm
      (.binary .ge (.var "currentAllowance") (.var "value")) = .ok (.bool true) := by
  simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [transferFromStoreCurrentAllowance_currentAllowance,
    transferFromStoreCurrentAllowance_value]
  simp [evalBinaryOp?, transferFromCurrentAllowanceValue, transferFromValueValue]
  exact henough

theorem evalExpr_transferFrom_require_allowance_false (evm : EVM.State) (I : ExecutionEnv)
    (hlt : (transferFromCurrentAllowanceWord evm I).toNat <
      (transferFromValueWord I).toNat) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferFromStoreCurrentAllowance evm I } evm
      (.binary .ge (.var "currentAllowance") (.var "value")) = .ok (.bool false) := by
  simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [transferFromStoreCurrentAllowance_currentAllowance,
    transferFromStoreCurrentAllowance_value]
  simp [evalBinaryOp?, transferFromCurrentAllowanceValue, transferFromValueValue]
  omega

def transferFromFromBalanceEvaledRef (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "balanceOf",
    steps := [.mindex (.address (AccountAddress.ofNat (transferFromFromWord I).toNat))] }

theorem evalStorageRef_transferFrom_from_balance_currentAllowance
    (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalStorageRef erc20Config
      { contract := erc20Contract, locals := transferFromStoreCurrentAllowance evm I } evm'
      (balanceOfRef (.var "from")) = .ok (transferFromFromBalanceEvaledRef I) := by
  simp [evalStorageRef, evalStorageRefStep, balanceOfRef, transferFromFromBalanceEvaledRef,
    transferFromFromValue, valueToKey?, EvalResult.seqList, EvalResult.bind,
    EvalResult.ofOption, bind, pure, evalExpr_transferFrom_from_currentAllowance]

theorem evalStorageRef_transferFrom_from_balance_fromBalance
    (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalStorageRef erc20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I } evm'
      (balanceOfRef (.var "from")) = .ok (transferFromFromBalanceEvaledRef I) := by
  simp [evalStorageRef, evalStorageRefStep, balanceOfRef, transferFromFromBalanceEvaledRef,
    transferFromFromValue, valueToKey?, EvalResult.seqList, EvalResult.bind,
    EvalResult.ofOption, bind, pure, evalExpr_transferFrom_from_fromBalance]

theorem evalExpr_transferFrom_from_balance (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferFromStoreCurrentAllowance evm I } evm
      (.storage (balanceOfRef (.var "from"))) =
        .ok (transferFromFromBalanceValue evm I) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int)
    (hbase := by
      simp only [balanceOfRef]
      rw [transferFromStoreCurrentAllowance, store_get_ne _ _ (by decide),
        transferFromStore_balanceOf])
    (her := evalStorageRef_transferFrom_from_balance_currentAllowance evm evm I)
    (hty := by simp [storageTypeAt?, transferFromFromBalanceEvaledRef, erc20Contract,
      erc20StorageDecls, uint256Storage, storageTypeStep?])
    (hloc := erc20Config_storage_balanceOf
      (.address (AccountAddress.ofNat (transferFromFromWord I).toNat)))]
  simp [show erc20Uint256Loc = uint256Loc from rfl, transferFromFromBalanceEvaledRef,
    transferFromFromSlot, transferFromFromBalanceWord,
    storageLocLoad_uint256]

theorem evalExpr_transferFrom_from_balance_fromBalance
    (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I } evm'
      (.storage (balanceOfRef (.var "from"))) =
        .ok (transferFromFromBalanceValue evm' I) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int)
    (hbase := by simpa [balanceOfRef] using transferFromStoreFromBalance_balanceOf evm I)
    (her := evalStorageRef_transferFrom_from_balance_fromBalance evm evm' I)
    (hty := by simp [storageTypeAt?, transferFromFromBalanceEvaledRef, erc20Contract,
      erc20StorageDecls, uint256Storage, storageTypeStep?])
    (hloc := erc20Config_storage_balanceOf
      (.address (AccountAddress.ofNat (transferFromFromWord I).toNat)))]
  simp [show erc20Uint256Loc = uint256Loc from rfl, transferFromFromBalanceEvaledRef,
    transferFromFromSlot, transferFromFromBalanceWord,
    storageLocLoad_uint256]

theorem evalExpr_transferFrom_require_from_true (evm : EVM.State) (I : ExecutionEnv)
    (henough : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord evm I).toNat) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I } evm
      (.binary .ge (.storage (balanceOfRef (.var "from"))) (.var "value")) = .ok (.bool true) := by
  conv_lhs => unfold evalExpr?
  rw [evalExpr_transferFrom_from_balance evm I,
    evalExpr_transferFrom_value_fromBalance evm evm I]
  simp [EvalResult.bind, bind, evalBinaryOp?, transferFromFromBalanceValue,
    transferFromValueValue]
  exact henough

theorem evalExpr_transferFrom_require_from_false (evm : EVM.State) (I : ExecutionEnv)
    (hlt : (transferFromFromBalanceWord evm I).toNat <
      (transferFromValueWord I).toNat) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I } evm
      (.binary .ge (.storage (balanceOfRef (.var "from"))) (.var "value")) = .ok (.bool false) := by
  conv_lhs => unfold evalExpr?
  rw [evalExpr_transferFrom_from_balance evm I,
    evalExpr_transferFrom_value_fromBalance evm evm I]
  simp [EvalResult.bind, bind, evalBinaryOp?, transferFromFromBalanceValue,
    transferFromValueValue]
  omega

theorem evalExpr_transferFrom_allowance_debit (evm : EVM.State) (I : ExecutionEnv)
    (henough : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord evm I).toNat) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I } evm
      (.binary .sub (.var "currentAllowance") (.var "value")) =
        .ok (.int (Int.ofNat (transferFromAllowanceDebitWord evm I).toNat)) := by
  have hsub :
      Int.ofNat (transferFromCurrentAllowanceWord evm I).toNat -
          Int.ofNat (transferFromValueWord I).toNat =
        Int.ofNat
          ((transferFromCurrentAllowanceWord evm I).toNat - (transferFromValueWord I).toNat) := by
    exact (Int.ofNat_sub henough).symm
  have htoNat : (transferFromAllowanceDebitWord evm I).toNat =
      (transferFromCurrentAllowanceWord evm I).toNat - (transferFromValueWord I).toNat := by
    unfold transferFromAllowanceDebitWord
    exact ulit_toNat' _ (lt_of_le_of_lt (Nat.sub_le _ _)
      (transferFromCurrentAllowanceWord evm I).val.isLt)
  simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [transferFromStoreFromBalance_currentAllowance, transferFromStoreFromBalance_value]
  simp [evalBinaryOp?, transferFromCurrentAllowanceValue, transferFromValueValue, hsub, htoNat]
  exact hsub

theorem transferFromAssignAllowance (evm : EVM.State) (I : ExecutionEnv) :
    assignStorageRef? erc20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I } evm
      .storage (allowanceRef (.var "from") sender)
      (.int (Int.ofNat (transferFromAllowanceDebitWord evm I).toNat)) =
        .ok ({ contract := erc20Contract, locals := transferFromStoreFromBalance evm I },
          transferFromAfterAllowanceState evm I) := by
  simp only [allowanceRef]
  have href : evalStorageRef erc20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I } evm
      { base := "allowance", steps := [.mindex (.var "from"), .mindex sender] } =
        .ok (transferFromAllowanceEvaledRef evm I) := by
    simp [evalStorageRef, evalStorageRefStep, sender, envValue, evalExpr?,
      transferFromAllowanceEvaledRef, transferFromFromValue, valueToKey?,
      EvalResult.seqList, EvalResult.bind, EvalResult.ofOption, bind, pure,
      evalExpr_transferFrom_from_fromBalance]
  apply assignStorageRef_storage_scalar (hbackend := rfl)
      (hleaf := Or.inl ⟨_, rfl⟩) (ty := uint256Storage)
      (hbase := by simpa [allowanceRef] using transferFromStoreFromBalance_allowance evm I)
      (her := href)
      (hty := by simp [storageTypeAt?, transferFromAllowanceEvaledRef, erc20Contract,
        erc20StorageDecls, uint256Storage, storageTypeStep?])
      (hloc := erc20Config_storage_allowance
        (.address (AccountAddress.ofNat (transferFromFromWord I).toNat))
        (.address evm.executionEnv.source))
  erw [storageLocStore_uint256]
  simp [transferFromAfterAllowanceState, transferFromAllowanceSlot]

theorem evalExpr_transferFrom_balance_debit_raw (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I } evm'
      (.binary .sub (.storage (balanceOfRef (.var "from"))) (.var "value")) =
        .ok (.int
          (Int.ofNat (transferFromFromBalanceWord evm' I).toNat -
            Int.ofNat (transferFromValueWord I).toNat)) := by
  conv_lhs => unfold evalExpr?
  rw [evalExpr_transferFrom_from_balance_fromBalance evm evm' I,
    evalExpr_transferFrom_value_fromBalance evm evm' I]
  simp [EvalResult.bind, bind, pure, evalBinaryOp?, transferFromFromBalanceValue,
    transferFromValueValue]

theorem evalExpr_transferFrom_balance_debit (evm evm' : EVM.State) (I : ExecutionEnv)
    (henough : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord evm' I).toNat) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I } evm'
      (valueInUInt256
        (.binary .sub (.storage (balanceOfRef (.var "from"))) (.var "value"))) =
        .ok (.int (Int.ofNat (transferFromBalanceDebitWord evm' I).toNat)) := by
  have hsub :
      Int.ofNat (transferFromFromBalanceWord evm' I).toNat -
          Int.ofNat (transferFromValueWord I).toNat =
        Int.ofNat
          ((transferFromFromBalanceWord evm' I).toNat - (transferFromValueWord I).toNat) := by
    exact (Int.ofNat_sub henough).symm
  have htoNat : (transferFromBalanceDebitWord evm' I).toNat =
      (transferFromFromBalanceWord evm' I).toNat - (transferFromValueWord I).toNat := by
    unfold transferFromBalanceDebitWord
    exact ulit_toNat' _ (lt_of_le_of_lt (Nat.sub_le _ _)
      (transferFromFromBalanceWord evm' I).val.isLt)
  have hltNat :
      (transferFromFromBalanceWord evm' I).toNat - (transferFromValueWord I).toNat <
        2 ^ 256 :=
    lt_of_le_of_lt (Nat.sub_le _ _) (by
      simpa [UInt256.toNat, UInt256.size] using
        (transferFromFromBalanceWord evm' I).val.isLt)
  have hlt : ¬ Int.ofNat
        ((transferFromFromBalanceWord evm' I).toNat - (transferFromValueWord I).toNat) ≥
      (2 : Int) ^ 256 := by
    exact not_le.mpr (Int.ofNat_lt.mpr hltNat)
  have hnotNeg : ¬
      (Int.ofNat
        ((transferFromFromBalanceWord evm' I).toNat - (transferFromValueWord I).toNat) < 0) := by
    exact not_lt_of_ge (Int.natCast_nonneg _)
  have hnotBound : ¬
      115792089237316195423570985008687907853269984665640564039457584007913129639936 ≤
        (transferFromFromBalanceWord evm' I).toNat - (transferFromValueWord I).toNat := by
    exact Nat.not_le_of_lt (by simpa using hltNat)
  conv_lhs =>
    unfold valueInUInt256
    unfold evalExpr?
  rw [evalExpr_transferFrom_balance_debit_raw evm evm' I, hsub]
  simp [EvalResult.bind, bind, pure, uint256Int, hlt, hnotNeg, hnotBound]
  by_cases hnegGuard :
      (↑((transferFromFromBalanceWord evm' I).toNat -
        (transferFromValueWord I).toNat) : Int) < 0
  · exact False.elim (hnotNeg hnegGuard)
  · rw [if_neg hnegGuard]
    rw [htoNat]

theorem evalExpr_transferFrom_balance_debit_revert (evm evm' : EVM.State) (I : ExecutionEnv)
    (hlt : (transferFromFromBalanceWord evm' I).toNat <
      (transferFromValueWord I).toNat) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I } evm'
      (valueInUInt256
        (.binary .sub (.storage (balanceOfRef (.var "from"))) (.var "value"))) =
        .revert := by
  have hneg :
      Int.ofNat (transferFromFromBalanceWord evm' I).toNat -
          Int.ofNat (transferFromValueWord I).toNat < 0 := by
    have hltInt : Int.ofNat (transferFromFromBalanceWord evm' I).toNat <
        Int.ofNat (transferFromValueWord I).toNat :=
      Int.ofNat_lt.mpr hlt
    omega
  have hnotEnough : ¬
      (transferFromValueWord I).toNat ≤ (transferFromFromBalanceWord evm' I).toNat :=
    Nat.not_le_of_lt hlt
  conv_lhs =>
    unfold valueInUInt256
    unfold evalExpr?
  rw [evalExpr_transferFrom_balance_debit_raw evm evm' I]
  simp [EvalResult.bind, bind, pure, uint256Int, hneg, hnotEnough]

theorem transferFromAssignFrom (evm : EVM.State) (I : ExecutionEnv) :
    assignStorageRef? erc20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I }
      (transferFromAfterAllowanceState evm I) .storage (balanceOfRef (.var "from"))
      (.int (Int.ofNat
        (transferFromBalanceDebitWord (transferFromAfterAllowanceState evm I) I).toNat)) =
        .ok ({ contract := erc20Contract, locals := transferFromStoreFromBalance evm I },
          transferFromAfterBalanceState evm I) := by
  simp only [balanceOfRef]
  have href := evalStorageRef_transferFrom_from_balance_fromBalance evm
    (transferFromAfterAllowanceState evm I) I
  simp only [balanceOfRef] at href
  apply assignStorageRef_storage_scalar (hbackend := rfl)
      (hleaf := Or.inl ⟨_, rfl⟩) (ty := uint256Storage)
      (hbase := by simpa [balanceOfRef] using transferFromStoreFromBalance_balanceOf evm I)
      (her := href)
      (hty := by simp [storageTypeAt?, transferFromFromBalanceEvaledRef, erc20Contract,
        erc20StorageDecls, uint256Storage, storageTypeStep?])
      (hloc := erc20Config_storage_balanceOf
        (.address (AccountAddress.ofNat (transferFromFromWord I).toNat)))
  erw [storageLocStore_uint256]
  simp [transferFromAfterBalanceState, transferFromFromSlot, transferFromAfterAllowance_codeOwner]

def transferFromToEvaledRef (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "balanceOf",
    steps := [.mindex (.address (AccountAddress.ofNat (transferFromToWord I).toNat))] }

theorem evalStorageRef_transferFrom_to_balance_fromBalance
    (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalStorageRef erc20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I } evm'
      (balanceOfRef (.var "to")) = .ok (transferFromToEvaledRef I) := by
  simp [evalStorageRef, evalStorageRefStep, balanceOfRef, transferFromToEvaledRef,
    transferFromToValue, valueToKey?, EvalResult.seqList, EvalResult.bind,
    EvalResult.ofOption, bind, pure, evalExpr_transferFrom_to_fromBalance]

theorem evalStorageRef_transferFrom_to_balance_newToBalance
    (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalStorageRef erc20Config
      { contract := erc20Contract, locals := transferFromStoreNewToBalance evm I } evm'
      (balanceOfRef (.var "to")) = .ok (transferFromToEvaledRef I) := by
  simp [evalStorageRef, evalStorageRefStep, balanceOfRef, transferFromToEvaledRef,
    transferFromToValue, valueToKey?, EvalResult.seqList, EvalResult.bind,
    EvalResult.ofOption, bind, pure, evalExpr_transferFrom_to_newToBalance]

theorem evalExpr_transferFrom_to_balance (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I }
      (transferFromAfterBalanceState evm I) (.storage (balanceOfRef (.var "to"))) =
        .ok (transferFromToBalanceValue evm I) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int)
    (hbase := by simpa [balanceOfRef] using transferFromStoreFromBalance_balanceOf evm I)
    (her := evalStorageRef_transferFrom_to_balance_fromBalance evm
      (transferFromAfterBalanceState evm I) I)
    (hty := by simp [storageTypeAt?, transferFromToEvaledRef, erc20Contract,
      erc20StorageDecls, uint256Storage, storageTypeStep?])
    (hloc := erc20Config_storage_balanceOf
      (.address (AccountAddress.ofNat (transferFromToWord I).toNat)))]
  simp [show erc20Uint256Loc = uint256Loc from rfl, transferFromToEvaledRef, transferFromToSlot,
    transferFromToBalanceWord,
    storageLocLoad_uint256, transferFromAfterBalance_codeOwner]

theorem evalExpr_transferFrom_newToBalance (evm : EVM.State) (I : ExecutionEnv)
    (hfit : transferFromNewToNat evm I < UInt256.size) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferFromStoreToBalance evm I }
      (transferFromAfterBalanceState evm I)
      (valueInUInt256 (.binary .add (.storage (balanceOfRef (.var "to"))) (.var "value"))) =
        .ok (transferFromNewToValue evm I) := by
  have hlt : ¬ Int.ofNat (transferFromNewToNat evm I) ≥ (2 : Int) ^ 256 := by
    exact not_le.mpr (Int.ofNat_lt.mpr (by simpa [UInt256.size] using hfit))
  conv_lhs =>
    unfold valueInUInt256
    unfold evalExpr?
  simp only [evalExpr?, evalExpr_transferFrom_to_balance]
  simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [transferFromStoreToBalance_value]
  simp [evalBinaryOp?, transferFromToBalanceValue, transferFromValueValue,
    transferFromNewToValue, transferFromNewToNat, uint256Int, hlt]
  constructor
  · omega
  · have hfitNat :
        (transferFromToBalanceWord evm I).toNat + (transferFromValueWord I).toNat < 2 ^ 256 := by
      simpa [transferFromNewToNat, UInt256.size] using hfit
    omega

theorem evalExpr_transferFrom_newToBalance_revert (evm : EVM.State) (I : ExecutionEnv)
    (hover : UInt256.size ≤ transferFromNewToNat evm I) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferFromStoreToBalance evm I }
      (transferFromAfterBalanceState evm I)
      (valueInUInt256 (.binary .add (.storage (balanceOfRef (.var "to"))) (.var "value"))) =
        .revert := by
  have hge : Int.ofNat (transferFromNewToNat evm I) ≥ (2 : Int) ^ 256 := by
    rw [UInt256.size] at hover
    exact Int.ofNat_le.mpr hover
  conv_lhs =>
    unfold valueInUInt256
    unfold evalExpr?
  simp only [evalExpr?, evalExpr_transferFrom_to_balance]
  simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [transferFromStoreToBalance_value]
  simp [evalBinaryOp?, transferFromToBalanceValue, transferFromValueValue,
    transferFromNewToValue, transferFromNewToNat, uint256Int]
  intro _
  simpa [transferFromNewToNat] using hge

theorem transferFromAssignTo (evm : EVM.State) (I : ExecutionEnv)
    (hfit : transferFromNewToNat evm I < UInt256.size) :
    assignStorageRef? erc20Config
      { contract := erc20Contract, locals := transferFromStoreNewToBalance evm I }
      (transferFromAfterBalanceState evm I) .storage (balanceOfRef (.var "to"))
      (transferFromNewToValue evm I) =
        .ok ({ contract := erc20Contract, locals := transferFromStoreNewToBalance evm I },
          transferFromPostState evm I) := by
  simp only [balanceOfRef]
  have href := evalStorageRef_transferFrom_to_balance_newToBalance evm
    (transferFromAfterBalanceState evm I) I
  simp only [balanceOfRef] at href
  apply assignStorageRef_storage_scalar (hbackend := rfl)
      (hleaf := Or.inl ⟨_, rfl⟩) (ty := uint256Storage)
      (hbase := by simpa [balanceOfRef] using transferFromStoreNewToBalance_balanceOf evm I)
      (her := href)
      (hty := by simp [storageTypeAt?, transferFromToEvaledRef, erc20Contract, erc20StorageDecls,
        uint256Storage, storageTypeStep?])
      (hloc := erc20Config_storage_balanceOf
        (.address (AccountAddress.ofNat (transferFromToWord I).toNat)))
  rw [← transferFromNewToWord_toNat evm I hfit]
  erw [storageLocStore_uint256]
  simp [transferFromPostState, transferFromToSlot, transferFromAfterBalance_codeOwner]

theorem evalExpr_transferFrom_from_newToBalance (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferFromStoreNewToBalance evm I } evm'
      (.var "from") = .ok (transferFromFromValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferFromStoreNewToBalance_from]

theorem evalExpr_transferFrom_value_newToBalance (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config
      { contract := erc20Contract, locals := transferFromStoreNewToBalance evm I } evm'
      (.var "value") = .ok (transferFromValueValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferFromStoreNewToBalance_value]

/-- The `Transfer(from, to, value)` event arguments evaluate at the final frame. -/
theorem evalExprs_transferFrom_event (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExprs? erc20Config
      { contract := erc20Contract, locals := transferFromStoreNewToBalance evm I } evm'
      [.var "from", .var "to", .var "value"]
      = .ok [transferFromFromValue I, transferFromToValue I, transferFromValueValue I] := by
  simp [evalExprs?, evalExpr_transferFrom_from_newToBalance, evalExpr_transferFrom_to_newToBalance,
    evalExpr_transferFrom_value_newToBalance, EvalResult.bind, bind, pure]

theorem erc20TransferFromBodyReturns (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hallowance : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord evm I).toNat)
    (hbalance : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord evm I).toNat)
    (hbalanceDebit : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord (transferFromAfterAllowanceState evm I) I).toNat)
    (hfit : transferFromNewToNat evm I < UInt256.size)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork erc20Config erc20Contract evm (transferFromStore I)
      transferFromTransition.body
      (.returned { contract := erc20Contract, locals := transferFromStoreNewToBalance evm I }
        (transferFromPostState evm I) (some [(.bool true)])) := by
  refine ExecFuncBody.execBlockRet ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transferFrom_currentAllowance evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transferFrom_require_allowance_true evm I hallowance)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transferFrom_require_from_true evm I hbalance)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (Or.inr hperm)
      (evalExpr_transferFrom_allowance_debit evm I hallowance)
      (transferFromAssignAllowance evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (Or.inr (by simpa [transferFromAfterAllowanceState] using hperm))
      (evalExpr_transferFrom_balance_debit evm (transferFromAfterAllowanceState evm I) I
        hbalanceDebit)
      (transferFromAssignFrom evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (Or.inr (by simpa [transferFromAfterBalanceState, transferFromAfterAllowanceState] using hperm))
      (evalExpr_transferFrom_newToBalance evm I hfit)
      (transferFromAssignTo evm I hfit)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.emit (by simpa [transferFromPostState, transferFromAfterBalanceState,
      transferFromAfterAllowanceState] using hperm)
      (evalExprs_transferFrom_event evm (transferFromPostState evm I) I)) ?_
  exact ExecBlock.consReturn (ExecStmt.return (by simp [evalExprs?, evalExpr?, EvalResult.bind, bind, pure]))

/-- Static mode: the body halts at its first storage write (the allowance debit). -/
theorem erc20TransferFromBodyStatic (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hallowance : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord evm I).toNat)
    (hbalance : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord evm I).toNat)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork erc20Config erc20Contract evm (transferFromStore I)
      transferFromTransition.body .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transferFrom_currentAllowance evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transferFrom_require_allowance_true evm I hallowance)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transferFrom_require_from_true evm I hbalance)) ?_
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (evalExpr_transferFrom_allowance_debit evm I hallowance)
      (transferFromAssignAllowance evm I) hperm)

theorem erc20TransferFromBodyReverts_allowance (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hlt : (transferFromCurrentAllowanceWord evm I).toNat <
      (transferFromValueWord I).toNat) :
    ExecTransitionBody fork erc20Config erc20Contract evm (transferFromStore I)
      transferFromTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transferFrom_currentAllowance evm I)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (evalExpr_transferFrom_require_allowance_false evm I hlt))

theorem erc20TransferFromBodyReverts_balance (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hallowance : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord evm I).toNat)
    (hlt : (transferFromFromBalanceWord evm I).toNat <
      (transferFromValueWord I).toNat) :
    ExecTransitionBody fork erc20Config erc20Contract evm (transferFromStore I)
      transferFromTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transferFrom_currentAllowance evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transferFrom_require_allowance_true evm I hallowance)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (evalExpr_transferFrom_require_from_false evm I hlt))

theorem erc20TransferFromBodyReverts_overflow (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hallowance : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord evm I).toNat)
    (hbalance : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord evm I).toNat)
    (hbalanceDebit : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord (transferFromAfterAllowanceState evm I) I).toNat)
    (hover : UInt256.size ≤ transferFromNewToNat evm I)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork erc20Config erc20Contract evm (transferFromStore I)
      transferFromTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transferFrom_currentAllowance evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transferFrom_require_allowance_true evm I hallowance)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transferFrom_require_from_true evm I hbalance)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (Or.inr hperm)
      (evalExpr_transferFrom_allowance_debit evm I hallowance)
      (transferFromAssignAllowance evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (Or.inr (by simpa [transferFromAfterAllowanceState] using hperm))
      (evalExpr_transferFrom_balance_debit evm (transferFromAfterAllowanceState evm I) I
        hbalanceDebit)
      (transferFromAssignFrom evm I)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.assignExprRevert (evalExpr_transferFrom_newToBalance_revert evm I hover))

theorem erc20TransferFromBodyReverts_balanceDebit (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hallowance : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord evm I).toNat)
    (hbalance : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord evm I).toNat)
    (hltDebit : (transferFromFromBalanceWord (transferFromAfterAllowanceState evm I) I).toNat <
      (transferFromValueWord I).toNat)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork erc20Config erc20Contract evm (transferFromStore I)
      transferFromTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transferFrom_currentAllowance evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transferFrom_require_allowance_true evm I hallowance)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transferFrom_require_from_true evm I hbalance)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (Or.inr hperm)
      (evalExpr_transferFrom_allowance_debit evm I hallowance)
      (transferFromAssignAllowance evm I)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.assignExprRevert
      (evalExpr_transferFrom_balance_debit_revert evm (transferFromAfterAllowanceState evm I) I
        hltDebit))

/-! ## EVM trace for `transferFrom(address,address,uint256)` -/

abbrev transferFromSenderWord (I : ExecutionEnv) : UInt256 :=
  approveOwnerWord I

theorem transferFromSenderWord_canonical (I : ExecutionEnv) :
    (transferFromSenderWord I).toNat < EVM.addressModulus :=
  approveOwnerWord_canonical I

theorem transferFromAllowanceKeccakSlot (I : ExecutionEnv)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus) :
    UInt256.ofNat (fromByteArrayBigEndian
        (Ethereum.KEC ((allowanceOuterHashMem (transferFromFromWord I)
          (transferFromSenderWord I)).readWithPadding 0 64)))
      = transferFromAllowanceSlotI I := by
  rw [allowanceOuterKeccakSlot_word (transferFromFromWord I) (transferFromSenderWord I)
    hcanonFrom (transferFromSenderWord_canonical I)]
  unfold transferFromAllowanceSlotI transferFromSenderWord
  rw [approveOwner_ofNat]

theorem transferFromFromKeccakSlot (I : ExecutionEnv)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus) :
    UInt256.ofNat (fromByteArrayBigEndian
        (Ethereum.KEC ((balanceOfHashMem (transferFromFromWord I)).readWithPadding 0 64)))
      = transferFromFromSlot I := by
  rw [balanceOfKeccakSlot_word (transferFromFromWord I) hcanonFrom]
  rfl

theorem transferFromToKeccakSlot (I : ExecutionEnv)
    (hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus) :
    UInt256.ofNat (fromByteArrayBigEndian
        (Ethereum.KEC ((balanceOfHashMem (transferFromToWord I)).readWithPadding 0 64)))
      = transferFromToSlot I := by
  rw [balanceOfKeccakSlot_word (transferFromToWord I) hcanonTo]
  rfl

theorem allowanceOuterHashMem_extract64_eq_solcFreePtrMem (owner spender : UInt256) :
    (allowanceOuterHashMem owner spender).extract 64 (allowanceOuterHashMem owner spender).size =
      solcFreePtrMem.extract 64 96 := by
  have hallow := allowanceOuterHashMem_read64 owner spender
  rw [readWithPadding_eq_extract _ 64 (by rw [allowanceOuterHashMem_size])] at hallow
  have hsolc := solcFreePtrMem_read64
  rw [readWithPadding_eq_extract _ 64 (by rw [solcFreePtrMem_size])] at hsolc
  rw [allowanceOuterHashMem_size]
  exact hallow.trans hsolc.symm

theorem allowanceOuterHashMem_writeBalanceSlot (owner spender : UInt256) :
    (UInt256.toByteArray (⟨0⟩ : UInt256)).write 0
      ((UInt256.toByteArray owner).write 0 (allowanceOuterHashMem owner spender) 0 32)
      32 32 = balanceOfHashMem owner := by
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
  have hallow0 : (allowanceOuterHashMem owner spender).extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  have hmidSize :
      ((UInt256.toByteArray owner).write 0 (allowanceOuterHashMem owner spender) 0 32).size =
        96 := by
    rw [write32_eq _ _ 0 (by rw [toByteArray_size])
        (by rw [allowanceOuterHashMem_size]; omega)]
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
      ByteArray.size_extract, ByteArray.size_extract, allowanceOuterHashMem_size,
      toByteArray_size]
    omega
  rw [write32_eq _ _ 32 (by rw [toByteArray_size]) (by rw [hmidSize]; omega)]
  have hhead :
      ((UInt256.toByteArray owner).write 0
        (allowanceOuterHashMem owner spender) 0 32).extract 0 32 =
        UInt256.toByteArray owner := by
    rw [write32_eq _ _ 0 (by rw [toByteArray_size])
        (by rw [allowanceOuterHashMem_size]; omega)]
    rw [hallow0, hownerFull, ByteArray.empty_append]
    rw [extract_append_left _ _ _ _ (by rw [toByteArray_size])]
    exact hownerFull
  have htail :
      ((UInt256.toByteArray owner).write 0
        (allowanceOuterHashMem owner spender) 0 32).extract 64
          ((UInt256.toByteArray owner).write 0
            (allowanceOuterHashMem owner spender) 0 32).size =
        solcFreePtrMem.extract 64 96 := by
    rw [write32_eq _ _ 0 (by rw [toByteArray_size])
        (by rw [allowanceOuterHashMem_size]; omega)]
    rw [hallow0, hownerFull, ByteArray.empty_append]
    have htail' :
        (UInt256.toByteArray owner ++
            (allowanceOuterHashMem owner spender).extract 32
              (allowanceOuterHashMem owner spender).size).extract 64
            (UInt256.toByteArray owner ++
              (allowanceOuterHashMem owner spender).extract 32
                (allowanceOuterHashMem owner spender).size).size =
          (allowanceOuterHashMem owner spender).extract 64
            (allowanceOuterHashMem owner spender).size := by
      rw [extract_append_right_window _ _ _ _ (by rw [toByteArray_size]; omega)]
      rw [ByteArray.size_append, toByteArray_size, ByteArray.size_extract,
        allowanceOuterHashMem_size]
      rw [extract_extract_BA]
      rfl
    rw [htail']
    exact allowanceOuterHashMem_extract64_eq_solcFreePtrMem owner spender
  rw [hhead, htail, hzeroFull]
  have hsolc0 : solcFreePtrMem.extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  have hsolcMidSize :
      ((UInt256.toByteArray owner).write 0 solcFreePtrMem 0 32).size = 96 := by
    rw [write32_eq _ _ 0 (by rw [toByteArray_size])
        (by rw [solcFreePtrMem_size]; omega)]
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
      ByteArray.size_extract, ByteArray.size_extract, solcFreePtrMem_size, toByteArray_size]
    omega
  have hsolcHead :
      ((UInt256.toByteArray owner).write 0 solcFreePtrMem 0 32).extract 0 32 =
        UInt256.toByteArray owner := by
    rw [write32_eq _ _ 0 (by rw [toByteArray_size])
        (by rw [solcFreePtrMem_size]; omega)]
    rw [hsolc0, hownerFull, ByteArray.empty_append]
    rw [extract_append_left _ _ _ _ (by rw [toByteArray_size])]
    exact hownerFull
  have hsolcTail :
      ((UInt256.toByteArray owner).write 0 solcFreePtrMem 0 32).extract 64
          ((UInt256.toByteArray owner).write 0 solcFreePtrMem 0 32).size =
        solcFreePtrMem.extract 64 96 := by
    rw [write32_eq _ _ 0 (by rw [toByteArray_size])
        (by rw [solcFreePtrMem_size]; omega)]
    rw [hsolc0, hownerFull, ByteArray.empty_append]
    have htail' :
        (UInt256.toByteArray owner ++ solcFreePtrMem.extract 32 solcFreePtrMem.size).extract 64
            (UInt256.toByteArray owner ++ solcFreePtrMem.extract 32 solcFreePtrMem.size).size =
          solcFreePtrMem.extract 64 96 := by
      rw [extract_append_right_window _ _ _ _ (by rw [toByteArray_size]; omega)]
      rw [ByteArray.size_append, toByteArray_size, ByteArray.size_extract, solcFreePtrMem_size]
      rw [extract_extract_BA]
      rfl
    exact htail'
  rw [← transferBalanceOwnerMem_writeSlot owner]
  unfold transferBalanceOwnerMem
  rw [write32_eq _ _ 32 (by rw [toByteArray_size]) (by rw [hsolcMidSize]; omega)]
  rw [hsolcHead, hsolcTail, hzeroFull]

theorem balanceOfHashMem_writeAllowanceSlot (owner : UInt256) :
    (UInt256.toByteArray (⟨1⟩ : UInt256)).write 0 (balanceOfHashMem owner) 32 32 =
      allowanceInnerHashMem owner := by
  have honeFull :
      (UInt256.toByteArray (⟨1⟩ : UInt256)).extract 0 32 =
        UInt256.toByteArray (⟨1⟩ : UInt256) := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray (⟨1⟩ : UInt256)).size ≤ 32
      rw [toByteArray_size])
  have hhead : (balanceOfHashMem owner).extract 0 32 = UInt256.toByteArray owner := by
    have h := balanceOfHashMem_read0 owner
    rw [readWithPadding_eq_extract _ 0 (by rw [balanceOfHashMem_size]; omega)] at h
    exact h
  have htail :
      (balanceOfHashMem owner).extract 64 (balanceOfHashMem owner).size =
        solcFreePtrMem.extract 64 96 := by
    have hbal := balanceOfHashMem_read64 owner
    rw [readWithPadding_eq_extract _ 64 (by rw [balanceOfHashMem_size])] at hbal
    have hsolc := solcFreePtrMem_read64
    rw [readWithPadding_eq_extract _ 64 (by rw [solcFreePtrMem_size])] at hsolc
    rw [balanceOfHashMem_size]
    exact hbal.trans hsolc.symm
  rw [write32_eq _ _ 32 (by rw [toByteArray_size])
      (by rw [balanceOfHashMem_size]; omega)]
  rw [hhead, htail, honeFull]
  have hownerFull : (UInt256.toByteArray owner).extract 0 32 = UInt256.toByteArray owner := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray owner).size ≤ 32
      rw [toByteArray_size])
  have hsolc0 : solcFreePtrMem.extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  have hsolcMidSize :
      ((UInt256.toByteArray owner).write 0 solcFreePtrMem 0 32).size = 96 := by
    rw [write32_eq _ _ 0 (by rw [toByteArray_size])
        (by rw [solcFreePtrMem_size]; omega)]
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
      ByteArray.size_extract, ByteArray.size_extract, solcFreePtrMem_size, toByteArray_size]
    omega
  have hsolcHead :
      ((UInt256.toByteArray owner).write 0 solcFreePtrMem 0 32).extract 0 32 =
        UInt256.toByteArray owner := by
    rw [write32_eq _ _ 0 (by rw [toByteArray_size])
        (by rw [solcFreePtrMem_size]; omega)]
    rw [hsolc0, hownerFull, ByteArray.empty_append]
    rw [extract_append_left _ _ _ _ (by rw [toByteArray_size])]
    exact hownerFull
  have hsolcTail :
      ((UInt256.toByteArray owner).write 0 solcFreePtrMem 0 32).extract 64
          ((UInt256.toByteArray owner).write 0 solcFreePtrMem 0 32).size =
        solcFreePtrMem.extract 64 96 := by
    rw [write32_eq _ _ 0 (by rw [toByteArray_size])
        (by rw [solcFreePtrMem_size]; omega)]
    rw [hsolc0, hownerFull, ByteArray.empty_append]
    rw [extract_append_right_window _ _ _ _ (by rw [toByteArray_size]; omega)]
    rw [ByteArray.size_append, toByteArray_size, ByteArray.size_extract, solcFreePtrMem_size]
    rw [extract_extract_BA]
    rfl
  rw [← approveInnerOwnerMem_writeSlot owner]
  unfold approveInnerOwnerMem
  rw [write32_eq _ _ 32 (by rw [toByteArray_size]) (by rw [hsolcMidSize]; omega)]
  rw [hsolcHead, hsolcTail, honeFull]

theorem erc20TransferFromX_toDecoder {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨178⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨2098⟩
        [⟨4⟩, UInt256.ofNat I.calldata.size, ⟨199⟩, ⟨204⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd⟩ := hreach
  have rd' := erc20Blocks.erc20_block_178 (by rd_stack) rd
  simp only [rd_block] at rd'
  rw [uadd_word_usub_ofNat_word (c := UInt256.ofNat 4)
    (by rw [show (UInt256.ofNat 4).toNat = 4 from rfl]; exact hsz4) hsize] at rd'
  exact ⟨_, _, rd'⟩

theorem erc20TransferFromX_dec1874_from {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨178⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨1874⟩
        [⟨4⟩ + ⟨0⟩, UInt256.ofNat I.calldata.size, ⟨2134⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩,
          ⟨0⟩, ⟨4⟩, UInt256.ofNat I.calldata.size, ⟨199⟩, ⟨204⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨96⟩ = ⟨0⟩ := by
    simpa using! solcCalldataStaticLenCheckOk (words := 3) hsz100 hszhi hsize
  obtain ⟨k, C, rd⟩ := erc20TransferFromX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) (by omega) hsize hreach
  exact ⟨_, _, erc20Blocks.erc20_block_2121 (by rd_stack)
    (erc20Blocks.erc20_block_2098_taken (by rd_stack) (by erw [hslt]; decide) rd)⟩

/-- The `from` address decode (success): one application of the shared `RD.erc20DecodeAddrOk`
    routine. -/
theorem erc20TransferFromX_dec2134 {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨178⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨2134⟩
        [transferFromFromWord I, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨4⟩,
          UInt256.ofNat I.calldata.size, ⟨199⟩, ⟨204⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd⟩ := erc20TransferFromX_dec1874_from
    (σ := σ) (A := A) (g := g) (sel := sel) hsz100 hsize hszhi hreach
  exact RD.erc20DecodeAddrOk rd hcanonFrom (by jump_dest) (by evm_ov)

theorem erc20TransferFromX_dec1874_to {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨178⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨1874⟩
        [⟨4⟩ + ⟨32⟩, UInt256.ofNat I.calldata.size, ⟨2151⟩, ⟨32⟩, ⟨0⟩,
          ⟨0⟩, transferFromFromWord I, ⟨4⟩, UInt256.ofNat I.calldata.size,
          ⟨199⟩, ⟨204⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd⟩ := erc20TransferFromX_dec2134
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz100 hsize hszhi hcanonFrom hreach
  exact ⟨_, _, erc20Blocks.erc20_block_2134 (by rd_stack) rd⟩

/-- The `to` address decode (success): a second application of the shared `RD.erc20DecodeAddrOk`
    routine. -/
theorem erc20TransferFromX_dec2151 {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨178⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨2151⟩
        [transferFromToWord I, ⟨32⟩, ⟨0⟩, ⟨0⟩, transferFromFromWord I, ⟨4⟩,
          UInt256.ofNat I.calldata.size, ⟨199⟩, ⟨204⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd⟩ := erc20TransferFromX_dec1874_to
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz100 hsize hszhi hcanonFrom hreach
  exact RD.erc20DecodeAddrOk rd hcanonTo (by jump_dest) (by evm_ov)

theorem erc20TransferFromX_dec1925_value {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨178⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨1925⟩
        [⟨4⟩ + ⟨64⟩, UInt256.ofNat I.calldata.size, ⟨2168⟩, ⟨64⟩, ⟨0⟩,
          transferFromToWord I, transferFromFromWord I, ⟨4⟩, UInt256.ofNat I.calldata.size,
          ⟨199⟩, ⟨204⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd⟩ := erc20TransferFromX_dec2151
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz100 hsize hszhi hcanonFrom hcanonTo hreach
  exact ⟨_, _, erc20Blocks.erc20_block_2151 (by rd_stack) rd⟩

theorem erc20TransferFromX_dec1903_value {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨178⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨1903⟩
        [transferFromValueWord I, ⟨1939⟩, transferFromValueWord I, ⟨4⟩ + ⟨64⟩,
          UInt256.ofNat I.calldata.size, ⟨2168⟩, ⟨64⟩, ⟨0⟩, transferFromToWord I,
          transferFromFromWord I, ⟨4⟩, UInt256.ofNat I.calldata.size, ⟨199⟩,
          ⟨204⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd⟩ := erc20TransferFromX_dec1925_value
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz100 hsize hszhi hcanonFrom hcanonTo hreach
  exact ⟨_, _, erc20Blocks.erc20_block_1925 (by rd_stack) rd⟩

open erc20Blocks in
theorem erc20TransferFromX_decoded {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨178⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨613⟩
        [transferFromValueWord I, transferFromToWord I, transferFromFromWord I, ⟨204⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, r0⟩ := erc20TransferFromX_dec1903_value
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz100 hsize hszhi hcanonFrom hcanonTo hreach
  have r1 := erc20_block_1903 (by rd_stack) r0
  have r2 := erc20_block_1894 (by rd_stack) (by jump_dest) r1
  have r3 := erc20_block_1912_taken (by rd_stack)
    (by erw [uInt256_eq_self (transferFromValueWord I)]; decide) r2
  have r4 := erc20_block_1922 (by rd_stack) (by jump_dest) r3
  have r5 := erc20_block_1939 (by rd_stack) (by jump_dest) r4
  have r6 := erc20_block_2168 (by rd_stack) (by jump_dest) r5
  exact ⟨_, _, erc20_block_199 (by rd_stack) r6⟩

/-- The address-mask cleanups of `from` and `msg.sender`, the allowance hash memories and slots,
    stated in the syntax of the generated block summaries. -/
theorem transferFromSenderClean (I : ExecutionEnv) :
    UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975)
      (transferFromSenderWord I) = transferFromSenderWord I :=
  solcAddrMask_clean_left (transferFromSenderWord_canonical I)

theorem transferFromInnerMem (owner : UInt256) :
    (UInt256.ofNat 1).toByteArray.write 0 (owner.toByteArray.write 0 solcFreePtrMem 0 32) 32 32
      = allowanceInnerHashMem owner :=
  approveInnerOwnerMem_writeSlot owner

theorem transferFromInnerMem' (owner : UInt256) :
    (UInt256.ofNat 1).toByteArray.write 0
        (owner.toByteArray.write 0 (balanceOfHashMem owner) 0 32) 32 32
      = allowanceInnerHashMem owner := by
  rw [balanceOfHashMem_writeOwner_self]
  exact balanceOfHashMem_writeAllowanceSlot owner

theorem transferFromOuterMem (owner spender : UInt256) :
    (allowanceInnerSlot owner).toByteArray.write 0
        (spender.toByteArray.write 0 (allowanceInnerHashMem owner) 0 32) 32 32
      = allowanceOuterHashMem owner spender :=
  approveOuterSpenderMem_writeSlot owner spender

theorem transferFromInnerSlot (owner : UInt256) :
    keccakWord ⟨0⟩ (UInt256.ofNat 64) (allowanceInnerHashMem owner)
      = allowanceInnerSlot owner := rfl

theorem transferFromCurrentAllowanceWord_eq {σ A I} {g : Sat256} :
    (σ.get? I.codeOwner |>.option ⟨0⟩
        fun ac => ac.storage.getD (transferFromAllowanceSlotI I) ⟨0⟩)
      = transferFromCurrentAllowanceWord (initState σ g A I) I := by
  simp [transferFromCurrentAllowanceWord, transferFromAllowanceSlot, transferFromAllowanceSlotI,
    initState, Stele.EVM.storageLoad, State.lookupAccount, Account.lookupStorage]

theorem transferFromFromBalanceWord_eq {σ A I} {g : Sat256} :
    (σ.get? I.codeOwner |>.option ⟨0⟩ fun ac => ac.storage.getD (transferFromFromSlot I) ⟨0⟩)
      = transferFromFromBalanceWord (initState σ g A I) I := by
  simp [transferFromFromBalanceWord, initState, Stele.EVM.storageLoad, State.lookupAccount,
    Account.lookupStorage]

theorem transferFromFromBalanceWord_after_eq {σ A I} {g : Sat256} :
    ((sstoreAccountMap I.codeOwner σ (transferFromAllowanceSlotI I)
          (transferFromAllowanceDebitWord (initState σ g A I) I)).get? I.codeOwner |>.option ⟨0⟩
        fun ac => ac.storage.getD (transferFromFromSlot I) ⟨0⟩)
      = transferFromFromBalanceWord
          (transferFromAfterAllowanceState (initState σ g A I) I) I := by
  unfold transferFromFromBalanceWord
  rw [transferFromAfterAllowance_codeOwner (initState σ g A I) I]
  simp [transferFromAfterAllowanceState, transferFromAllowanceSlot, transferFromAllowanceSlotI,
    initState, Stele.EVM.storageLoad, State.lookupAccount, Account.lookupStorage,
    storageStore_accountMap]

theorem transferFromToBalanceWord_eq {σ A I} {g : Sat256} :
    ((sstoreAccountMap I.codeOwner
          (sstoreAccountMap I.codeOwner σ (transferFromAllowanceSlotI I)
            (transferFromAllowanceDebitWord (initState σ g A I) I))
          (transferFromFromSlot I)
          (transferFromBalanceDebitWord
            (transferFromAfterAllowanceState (initState σ g A I) I) I)).get? I.codeOwner |>.option ⟨0⟩
        fun ac => ac.storage.getD (transferFromToSlot I) ⟨0⟩)
      = transferFromToBalanceWord (initState σ g A I) I := by
  simp [transferFromToBalanceWord, transferFromAfterBalanceState,
    transferFromAfterAllowanceState, transferFromAllowanceSlot, transferFromAllowanceSlotI,
    initState, Stele.EVM.storageLoad, State.lookupAccount, Account.lookupStorage,
    storageStore_accountMap, transferFromAfterAllowance_codeOwner]

open erc20Blocks in
/-- `transferFrom` loads `allowance[from][msg.sender]` and `balanceOf[from]`, passes both
    requirements and reaches the allowance debit (pc 932). -/
theorem erc20TransferFromX_afterBalance {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus)
    (hallowance : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord (initState σ g A I) I).toNat)
    (hbalance : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord (initState σ g A I) I).toNat)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨178⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ aw k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨932⟩
        [transferFromCurrentAllowanceWord (initState σ g A I) I, ⟨0⟩,
          transferFromValueWord I, transferFromToWord I, transferFromFromWord I, ⟨204⟩, sel]
        (balanceOfHashMem (transferFromFromWord I)) aw ByteArray.empty σ k C := by
  obtain ⟨k, C, r0⟩ := erc20TransferFromX_decoded
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz100 hsize hszhi hcanonFrom hcanonTo hreach
  have hfromClean : UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975)
      (transferFromFromWord I) = transferFromFromWord I := solcAddrMask_clean_left hcanonFrom
  have hkA : keccakWord ⟨0⟩ (UInt256.ofNat 64)
      (allowanceOuterHashMem (transferFromFromWord I) (transferFromSenderWord I))
      = transferFromAllowanceSlotI I := transferFromAllowanceKeccakSlot I hcanonFrom
  have hkF : keccakWord ⟨0⟩ (UInt256.ofNat 64) (balanceOfHashMem (transferFromFromWord I))
      = transferFromFromSlot I := transferFromFromKeccakSlot I hcanonFrom
  have hltA : UInt256.lt (transferFromCurrentAllowanceWord (initState σ g A I) I)
      (transferFromValueWord I) = ⟨0⟩ := ult_zero hallowance
  have hltB : UInt256.lt (transferFromFromBalanceWord (initState σ g A I) I)
      (transferFromValueWord I) = ⟨0⟩ := ult_zero hbalance
  obtain ⟨_, _, r1⟩ := erc20_block_613_taken (by rd_stack)
    (by simp only [erc20_lit0, erc20_lit32', erc20_lit64, hfromClean, transferFromSenderClean,
          transferFromInnerMem, transferFromInnerSlot, transferFromOuterMem, hkA,
          transferFromCurrentAllowanceWord_eq (A := A) (g := g), hltA]; decide) r0
  have r1 := r1.erc20Cast
    (stk' := [transferFromCurrentAllowanceWord (initState σ g A I) I, ⟨0⟩,
      transferFromValueWord I, transferFromToWord I, transferFromFromWord I, ⟨204⟩, sel])
    (mem' := allowanceOuterHashMem (transferFromFromWord I) (transferFromSenderWord I))
    (by simp only [rd_block, erc20_lit0, erc20_lit32', erc20_lit64, hfromClean,
          transferFromSenderClean, transferFromInnerMem, transferFromInnerSlot,
          transferFromOuterMem, hkA, transferFromCurrentAllowanceWord_eq (A := A) (g := g)])
    (by simp only [rd_block, erc20_lit0, erc20_lit32', erc20_lit64, hfromClean,
          transferFromSenderClean, transferFromInnerMem, transferFromInnerSlot,
          transferFromOuterMem]) rfl
  obtain ⟨_, _, r2⟩ := erc20_block_805_taken (by rd_stack)
    (by simp only [erc20_lit0, erc20_lit32', erc20_lit64, hfromClean,
          allowanceOuterHashMem_writeBalanceSlot, hkF,
          transferFromFromBalanceWord_eq (A := A) (g := g), hltB]; decide) r1
  exact ⟨_, _, _, r2.erc20Cast rfl
    (by simp only [rd_block, erc20_lit0, erc20_lit32', hfromClean,
          allowanceOuterHashMem_writeBalanceSlot]) rfl⟩

open erc20Blocks in
/-- After the checked allowance subtraction, at the allowance-debit block (pc 944). -/
theorem erc20TransferFromX_afterAllowanceSub {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus)
    (hallowance : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord (initState σ g A I) I).toNat)
    (hbalance : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord (initState σ g A I) I).toNat)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨178⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ aw k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨944⟩
        [transferFromAllowanceDebitWord (initState σ g A I) I,
          transferFromCurrentAllowanceWord (initState σ g A I) I, ⟨0⟩,
          transferFromValueWord I, transferFromToWord I, transferFromFromWord I, ⟨204⟩, sel]
        (balanceOfHashMem (transferFromFromWord I)) aw ByteArray.empty σ k C := by
  obtain ⟨_, _, _, r0⟩ := erc20TransferFromX_afterBalance
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz100 hsize hszhi hcanonFrom hcanonTo hallowance hbalance hreach
  obtain ⟨_, _, r1⟩ := erc20CheckedSub (erc20_block_932 (by rd_stack) r0) hallowance
    (by jump_dest) (by simp)
  have hdebit :
      UInt256.sub
          (transferFromCurrentAllowanceWord (initState σ g A I) I)
          (transferFromValueWord I) =
        transferFromAllowanceDebitWord (initState σ g A I) I := by
    apply u256_inj
    rw [usub_toNat hallowance]
    unfold transferFromAllowanceDebitWord
    rw [ulit_toNat' _ (lt_of_le_of_lt
      (Nat.sub_le
        (transferFromCurrentAllowanceWord (initState σ g A I) I).toNat
        (transferFromValueWord I).toNat)
      (transferFromCurrentAllowanceWord (initState σ g A I) I).val.isLt)]
  rw [hdebit] at r1
  exact ⟨_, _, _, r1⟩

/-- The allowance-debit block (pc 944) up to its `SSTORE`, which halts in static mode: the
    first steps of the generated summary `erc20_block_944`, ending in `RD.sstoreStatic`. -/
theorem erc20TransferFromStatic944 {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hperm : ee.perm = false)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 944)
      (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C) :
    RDstatic fork erc20Bytecode g s0 := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 944) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 1) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup8 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d4.head (by evm_ov)
  have d5 := d4.next 21 rfl
  have r6 := r5.and d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d6.head (by evm_ov)
  have d7 := d6.next 21 rfl
  have r8 := r7.and d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup2 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genMstore r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 32) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.add d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := RD.genMstore r14 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 32) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.add d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push0 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := RD.genKeccak256 r18 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push0 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.caller d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d21.head (by evm_ov)
  have d22 := d21.next 21 rfl
  have r23 := r22.and d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d23.head (by evm_ov)
  have d24 := d23.next 21 rfl
  have r25 := r24.and d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.dup2 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := RD.genMstore r26 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.push1 (UInt256.ofNat 32) d27.head (by evm_ov)
  have d28 := d27.next 2 rfl
  have r29 := r28.add d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.swap1 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.dup2 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := RD.genMstore r31 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.push1 (UInt256.ofNat 32) d32.head (by evm_ov)
  have d33 := d32.next 2 rfl
  have r34 := r33.add d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push0 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := RD.genKeccak256 r35 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.dup2 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.swap1 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  exact RD.sstoreStatic r38 hperm d38.head (by evm_ov)

/-- In static mode the run halts at the allowance-debit `SSTORE`. -/
theorem erc20TransferFromX_static {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus)
    (hallowance : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord (initState σ g A I) I).toNat)
    (hbalance : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord (initState σ g A I) I).toNat)
    (hpf : I.perm = false)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨178⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDstatic fork erc20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, _, r0⟩ := erc20TransferFromX_afterAllowanceSub
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz100 hsize hszhi hcanonFrom hcanonTo hallowance hbalance hreach
  exact erc20TransferFromStatic944 (by rd_stack) hpf r0

open erc20Blocks in
/-- The allowance debit is stored and `balanceOf[from]` is reloaded for the checked
    subtraction (pc 2552). -/
theorem erc20TransferFromX_toBalanceSub {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus)
    (hallowance : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord (initState σ g A I) I).toNat)
    (hbalance : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord (initState σ g A I) I).toNat)
    (hperm : I.perm = true)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨178⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ aw k C, RD fork erc20Bytecode I g (initState σ g A I) (UInt256.ofNat 2552)
        [transferFromFromBalanceWord (transferFromAfterAllowanceState (initState σ g A I) I) I,
          transferFromValueWord I, ⟨1143⟩, ⟨0⟩, transferFromFromSlot I,
          transferFromValueWord I, transferFromCurrentAllowanceWord (initState σ g A I) I, ⟨0⟩,
          transferFromValueWord I, transferFromToWord I, transferFromFromWord I, ⟨204⟩, sel]
        (balanceOfHashMem (transferFromFromWord I)) aw ByteArray.empty
        (sstoreAccountMap I.codeOwner σ (transferFromAllowanceSlotI I)
          (transferFromAllowanceDebitWord (initState σ g A I) I)) k C := by
  obtain ⟨_, _, _, r0⟩ := erc20TransferFromX_afterAllowanceSub
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz100 hsize hszhi hcanonFrom hcanonTo hallowance hbalance hreach
  have hfromClean : UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975)
      (transferFromFromWord I) = transferFromFromWord I := solcAddrMask_clean_left hcanonFrom
  have hkA : keccakWord ⟨0⟩ (UInt256.ofNat 64)
      (allowanceOuterHashMem (transferFromFromWord I) (transferFromSenderWord I))
      = transferFromAllowanceSlotI I := transferFromAllowanceKeccakSlot I hcanonFrom
  have hkF : keccakWord ⟨0⟩ (UInt256.ofNat 64) (balanceOfHashMem (transferFromFromWord I))
      = transferFromFromSlot I := transferFromFromKeccakSlot I hcanonFrom
  obtain ⟨_, _, r1⟩ := erc20_block_944 (by rd_stack) hperm r0
  have r1 := r1.erc20Cast
    (stk' := [⟨1143⟩,
      transferFromFromBalanceWord (transferFromAfterAllowanceState (initState σ g A I) I) I,
      transferFromValueWord I, ⟨0⟩, transferFromFromSlot I,
      transferFromValueWord I, transferFromCurrentAllowanceWord (initState σ g A I) I, ⟨0⟩,
      transferFromValueWord I, transferFromToWord I, transferFromFromWord I, ⟨204⟩, sel])
    (mem' := balanceOfHashMem (transferFromFromWord I))
    (acc' := (sstoreAccountMap I.codeOwner σ (transferFromAllowanceSlotI I)
          (transferFromAllowanceDebitWord (initState σ g A I) I)))
    (by simp only [rd_block, erc20_lit0, erc20_lit32', erc20_lit64, hfromClean,
          transferFromSenderClean, transferFromInnerMem', transferFromInnerSlot,
          transferFromOuterMem, hkA, allowanceOuterHashMem_writeBalanceSlot, hkF,
          transferFromFromBalanceWord_after_eq (A := A) (g := g)]; rfl)
    (by simp only [rd_block, erc20_lit0, erc20_lit32', erc20_lit64, hfromClean,
          transferFromSenderClean, transferFromInnerMem', transferFromInnerSlot,
          transferFromOuterMem, allowanceOuterHashMem_writeBalanceSlot])
    (by simp only [erc20_lit0, erc20_lit32', erc20_lit64, hfromClean,
          transferFromSenderClean, transferFromInnerMem', transferFromInnerSlot,
          transferFromOuterMem, hkA])
  exact ⟨_, _, _, erc20_block_1137 (by rd_stack) r1⟩

theorem erc20TransferFromX_balanceDebitUnderflow {σ A I}
    {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4) (hperm : I.perm = true)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus)
    (hallowance : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord (initState σ g A I) I).toNat)
    (hbalance : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord (initState σ g A I) I).toNat)
    (hltDebit :
      (transferFromFromBalanceWord
        (transferFromAfterAllowanceState (initState σ g A I) I) I).toNat <
        (transferFromValueWord I).toNat)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨178⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, _, r0⟩ := erc20TransferFromX_toBalanceSub
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz100 hsize hszhi hcanonFrom hcanonTo hallowance hbalance hperm hreach
  exact erc20CheckedSub_underflow r0 hltDebit (by simp)

open erc20Blocks in
/-- The `from` debit is stored and `balanceOf[to]` is loaded for the checked addition. -/
theorem erc20TransferFromX_toAdd {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4) (hperm : I.perm = true)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus)
    (hallowance : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord (initState σ g A I) I).toNat)
    (hbalance : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord (initState σ g A I) I).toNat)
    (hbalanceDebit : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord
        (transferFromAfterAllowanceState (initState σ g A I) I) I).toNat)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨178⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ aw k C, RD fork erc20Bytecode I g (initState σ g A I) (UInt256.ofNat 2603)
        [transferFromToBalanceWord (initState σ g A I) I, transferFromValueWord I, ⟨1225⟩,
          ⟨0⟩, transferFromToSlot I, transferFromValueWord I,
          transferFromCurrentAllowanceWord (initState σ g A I) I, ⟨0⟩,
          transferFromValueWord I, transferFromToWord I, transferFromFromWord I, ⟨204⟩, sel]
        (balanceOfHashMem (transferFromToWord I)) aw ByteArray.empty
        (sstoreAccountMap I.codeOwner
          (sstoreAccountMap I.codeOwner σ (transferFromAllowanceSlotI I)
            (transferFromAllowanceDebitWord (initState σ g A I) I))
          (transferFromFromSlot I)
          (transferFromBalanceDebitWord
            (transferFromAfterAllowanceState (initState σ g A I) I) I)) k C := by
  obtain ⟨_, _, _, r0⟩ := erc20TransferFromX_toBalanceSub
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz100 hsize hszhi hcanonFrom hcanonTo hallowance hbalance hperm hreach
  obtain ⟨_, _, r1⟩ := erc20CheckedSub r0 hbalanceDebit (by jump_dest) (by simp)
  have hdebit :
      UInt256.sub
          (transferFromFromBalanceWord
            (transferFromAfterAllowanceState (initState σ g A I) I) I)
          (transferFromValueWord I) =
        transferFromBalanceDebitWord
          (transferFromAfterAllowanceState (initState σ g A I) I) I := by
    apply u256_inj
    rw [usub_toNat hbalanceDebit]
    unfold transferFromBalanceDebitWord
    rw [ulit_toNat' _ (lt_of_le_of_lt
      (Nat.sub_le
        (transferFromFromBalanceWord
          (transferFromAfterAllowanceState (initState σ g A I) I) I).toNat
        (transferFromValueWord I).toNat)
      (transferFromFromBalanceWord
        (transferFromAfterAllowanceState (initState σ g A I) I) I).val.isLt)]
  rw [hdebit] at r1
  have htoClean : UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975)
      (transferFromToWord I) = transferFromToWord I := solcAddrMask_clean_left hcanonTo
  have hkT : keccakWord ⟨0⟩ (UInt256.ofNat 64) (balanceOfHashMem (transferFromToWord I))
      = transferFromToSlot I := transferFromToKeccakSlot I hcanonTo
  obtain ⟨_, _, r2⟩ := erc20_block_1143 (by rd_stack) hperm r1
  exact ⟨_, _, _, r2.erc20Cast
    (by simp only [rd_block, erc20_lit0, erc20_lit32', erc20_lit64, htoClean,
          balanceOfHashMem_rehash, hkT, transferFromToBalanceWord_eq (A := A) (g := g)]; rfl)
    (by simp only [rd_block, erc20_lit0, erc20_lit32', htoClean, balanceOfHashMem_rehash]) rfl⟩

theorem erc20TransferFromX_afterAdd {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4) (hperm : I.perm = true)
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
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨178⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ aw k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨1225⟩
        [transferFromNewToWord (initState σ g A I) I, ⟨0⟩, transferFromToSlot I,
          transferFromValueWord I, transferFromCurrentAllowanceWord (initState σ g A I) I, ⟨0⟩,
          transferFromValueWord I, transferFromToWord I, transferFromFromWord I, ⟨204⟩, sel]
        (balanceOfHashMem (transferFromToWord I)) aw ByteArray.empty
        (sstoreAccountMap I.codeOwner
          (sstoreAccountMap I.codeOwner σ (transferFromAllowanceSlotI I)
            (transferFromAllowanceDebitWord (initState σ g A I) I))
          (transferFromFromSlot I)
          (transferFromBalanceDebitWord
            (transferFromAfterAllowanceState (initState σ g A I) I) I)) k C := by
  obtain ⟨_, _, _, r0⟩ := erc20TransferFromX_toAdd
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz100 hsize hszhi hperm hcanonFrom hcanonTo hallowance hbalance hbalanceDebit hreach
  obtain ⟨_, _, r1⟩ := erc20CheckedAdd r0 (by simpa [transferFromNewToNat] using hfit)
    (by jump_dest) (by simp)
  have hnew :
      transferFromToBalanceWord (initState σ g A I) I + transferFromValueWord I =
        transferFromNewToWord (initState σ g A I) I := by
    apply u256_inj
    rw [uadd_toNat, Nat.mod_eq_of_lt (by simpa [transferFromNewToNat] using hfit)]
    unfold transferFromNewToWord
    rw [ulit_toNat' _ hfit]
    rfl
  rw [hnew] at r1
  exact ⟨_, _, _, r1⟩

open erc20Blocks in
theorem erc20X_transferFrom {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4) (hperm : I.perm = true)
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
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨178⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork erc20Bytecode g (initState σ g A I)
      (sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner
          (sstoreAccountMap I.codeOwner σ (transferFromAllowanceSlotI I)
            (transferFromAllowanceDebitWord (initState σ g A I) I))
          (transferFromFromSlot I)
          (transferFromBalanceDebitWord
            (transferFromAfterAllowanceState (initState σ g A I) I) I))
        (transferFromToSlot I)
        (transferFromNewToWord (initState σ g A I) I))
      (UInt256.toByteArray (⟨1⟩ : UInt256)) := by
  obtain ⟨_, _, _, r0⟩ := erc20TransferFromX_afterAdd
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz100 hsize hszhi hperm hcanonFrom hcanonTo hallowance hbalance hbalanceDebit hfit hreach
  have hfromClean : UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975)
      (transferFromFromWord I) = transferFromFromWord I := solcAddrMask_clean_left hcanonFrom
  have htoClean : UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975)
      (transferFromToWord I) = transferFromToWord I := solcAddrMask_clean_left hcanonTo
  have hml : memLoad (UInt256.ofNat 64) (balanceOfHashMem (transferFromToWord I)) = ⟨128⟩ :=
    memLoad64_of_read (by rw [balanceOfHashMem_size]; decide) (balanceOfHashMem_read64 _)
  obtain ⟨_, _, r1⟩ := erc20_block_1225 (by rd_stack) hperm r0
  have r1 := r1.erc20Cast
    (stk' := [⟨128⟩, transferFromValueWord I, ⟨1325⟩, transferTransferTopic,
      transferFromFromWord I, transferFromToWord I,
      transferFromCurrentAllowanceWord (initState σ g A I) I, ⟨0⟩,
      transferFromValueWord I, transferFromToWord I, transferFromFromWord I, ⟨204⟩, sel])
    (by simp only [rd_block, hml, hfromClean, htoClean]; rfl) rfl rfl
  obtain ⟨_, _, _, r2⟩ := erc20EncodeUint256 r1 (by jump_dest) (by simp)
  have r3 := erc20_block_1325 (by rd_stack) hperm (by jump_dest) r2
  have r4 := erc20_block_204 (by rd_stack) r3
  obtain ⟨_, _, _, r5⟩ := erc20EncodeBool r4 (by jump_dest) (by simp)
  have r6 := erc20_block_217 (by rd_stack) r5
  have hw2 := erc20Write128 (transferFromValueWord I) (⟨128⟩ + ⟨0⟩) (by decide)
    (Or.inl (balanceOfHashMem_size (transferFromToWord I))) (balanceOfHashMem_read64 _)
  rw [memLoad64_of_read (by omega) hw2.2.1] at r6
  have hw3 := erc20Write128 (UInt256.isZero (UInt256.isZero (UInt256.ofNat 1))) (⟨128⟩ + ⟨0⟩)
    (by decide) (Or.inr hw2.1) hw2.2.1
  rw [erc20ReturnData _ hw3.1 hw3.2.1 hw3.2.2,
    show UInt256.isZero (UInt256.isZero (UInt256.ofNat 1)) = ⟨1⟩ from by decide] at r6
  exact r6

theorem erc20TransferFromX_overflow {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4) (hperm : I.perm = true)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus)
    (hallowance : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord (initState σ g A I) I).toNat)
    (hbalance : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord (initState σ g A I) I).toNat)
    (hbalanceDebit : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord
        (transferFromAfterAllowanceState (initState σ g A I) I) I).toNat)
    (hover : UInt256.size ≤
      transferFromNewToNat (initState σ g A I) I)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨178⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, _, r0⟩ := erc20TransferFromX_toAdd
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz100 hsize hszhi hperm hcanonFrom hcanonTo hallowance hbalance hbalanceDebit hreach
  exact erc20CheckedAdd_overflow r0 (by simpa [transferFromNewToNat] using hover) (by simp)

theorem erc20TransferFromX_shortarg {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 100)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨178⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc20Bytecode g (initState σ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨96⟩ = ⟨1⟩ := by
    simpa using! solcCalldataStaticLenCheckShort (words := 3) hsz4
      (by simpa using hshort) hsize (by norm_num)
  obtain ⟨k, C, rd⟩ := erc20TransferFromX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz4 hsize hreach
  exact erc20Blocks.erc20_block_1800 (by rd_stack) (erc20Blocks.erc20_block_2113 (by rd_stack)
    (erc20Blocks.erc20_block_2098_fallthrough (by rd_stack) (by erw [hslt]; decide) rd))

theorem erc20TransferFromX_hugearg {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨178⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc20Bytecode g (initState σ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨96⟩ = ⟨1⟩ := by
    simpa using! solcCalldataStaticLenCheckHuge (words := 3) hbig hsize (by norm_num)
  obtain ⟨k, C, rd⟩ := erc20TransferFromX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz4 hsize hreach
  exact erc20Blocks.erc20_block_1800 (by rd_stack) (erc20Blocks.erc20_block_2113 (by rd_stack)
    (erc20Blocks.erc20_block_2098_fallthrough (by rd_stack) (by erw [hslt]; decide) rd))

theorem erc20TransferFromX_noncanon_from {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hnc : UInt256.eq (transferFromFromWord I)
      (UInt256.land (transferFromFromWord I) erc20AddrMask) = ⟨0⟩)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨178⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc20Bytecode g (initState σ g A I) := by
  obtain ⟨k, C, rd⟩ := erc20TransferFromX_dec1874_from
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz100 hsize hszhi hreach
  exact RD.erc20DecodeAddrRevert rd hnc (by evm_ov)

theorem erc20TransferFromX_noncanon_to {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hnc : UInt256.eq (transferFromToWord I)
      (UInt256.land (transferFromToWord I) erc20AddrMask) = ⟨0⟩)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨178⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc20Bytecode g (initState σ g A I) := by
  obtain ⟨k, C, rd⟩ := erc20TransferFromX_dec1874_to
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz100 hsize hszhi hcanonFrom hreach
  exact RD.erc20DecodeAddrRevert rd hnc (by evm_ov)

theorem erc20TransferFromSelector_size {I : ExecutionEnv}
    (hsel : ((⟨#[0x23, 0xb8, 0x72, 0xdd]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x23, 0xb8, 0x72, 0xdd]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem erc20Dispatch_transferFrom {cd : ByteArray}
    (hsel : ((⟨#[0x23, 0xb8, 0x72, 0xdd]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg erc20Contract cd = some transferFromTransition := by
  have hcd := (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [transferTransition, approveTransition])
    (post := [balanceOfTransition, allowanceTransition, totalSupplyTransition])
    rfl rfl ?_ (by rw [selectorOf, erc20TransferFromSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · rw [selectorOf, erc20TransferSelectorBytes, hcd]; decide
  · rw [selectorOf, erc20ApproveSelectorBytes, hcd]; decide

open erc20Blocks in
/-- ERC20-local trace fact for the `require(currentAllowance >= value)` failure path.
    The branch builds `Error("ERC20: insufficient allowance")` and reverts. -/
theorem erc20TransferFromX_insufficientAllowance {σ A I}
    {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus)
    (hlt : (transferFromCurrentAllowanceWord (initState σ g A I) I).toNat <
      (transferFromValueWord I).toNat)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨178⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc20Bytecode g (initState σ g A I) := by
  obtain ⟨k, C, r0⟩ := erc20TransferFromX_decoded
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz100 hsize hszhi hcanonFrom hcanonTo hreach
  have hfromClean : UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975)
      (transferFromFromWord I) = transferFromFromWord I := solcAddrMask_clean_left hcanonFrom
  have hkA : keccakWord ⟨0⟩ (UInt256.ofNat 64)
      (allowanceOuterHashMem (transferFromFromWord I) (transferFromSenderWord I))
      = transferFromAllowanceSlotI I := transferFromAllowanceKeccakSlot I hcanonFrom
  have hltA : UInt256.lt (transferFromCurrentAllowanceWord (initState σ g A I) I)
      (transferFromValueWord I) = ⟨1⟩ := ult_one hlt
  obtain ⟨_, _, r1⟩ := erc20_block_613_fallthrough (by rd_stack)
    (by simp only [erc20_lit0, erc20_lit32', erc20_lit64, hfromClean, transferFromSenderClean,
          transferFromInnerMem, transferFromInnerSlot, transferFromOuterMem, hkA,
          transferFromCurrentAllowanceWord_eq (A := A) (g := g), hltA]; decide) r0
  obtain ⟨_, _, _, _, _, r2⟩ := erc20ErrorInsufficientAllowance (by simp [rd_block]) (by jump_dest)
    (erc20_block_747 (by rd_stack) r1)
  exact erc20_block_796 (by rd_stack) r2

open erc20Blocks in
/-- ERC20-local trace fact for the `require(balanceOf[from] >= value)` failure path.
    The branch builds `Error("ERC20: insufficient balance")` and reverts. -/
theorem erc20TransferFromX_insufficientBalance {σ A I}
    {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus)
    (hallowance : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord (initState σ g A I) I).toNat)
    (hlt : (transferFromFromBalanceWord (initState σ g A I) I).toNat <
      (transferFromValueWord I).toNat)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨178⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc20Bytecode g (initState σ g A I) := by
  obtain ⟨k, C, r0⟩ := erc20TransferFromX_decoded
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz100 hsize hszhi hcanonFrom hcanonTo hreach
  have hfromClean : UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975)
      (transferFromFromWord I) = transferFromFromWord I := solcAddrMask_clean_left hcanonFrom
  have hkA : keccakWord ⟨0⟩ (UInt256.ofNat 64)
      (allowanceOuterHashMem (transferFromFromWord I) (transferFromSenderWord I))
      = transferFromAllowanceSlotI I := transferFromAllowanceKeccakSlot I hcanonFrom
  have hkF : keccakWord ⟨0⟩ (UInt256.ofNat 64) (balanceOfHashMem (transferFromFromWord I))
      = transferFromFromSlot I := transferFromFromKeccakSlot I hcanonFrom
  have hltA : UInt256.lt (transferFromCurrentAllowanceWord (initState σ g A I) I)
      (transferFromValueWord I) = ⟨0⟩ := ult_zero hallowance
  have hltB : UInt256.lt (transferFromFromBalanceWord (initState σ g A I) I)
      (transferFromValueWord I) = ⟨1⟩ := ult_one hlt
  obtain ⟨_, _, r1⟩ := erc20_block_613_taken (by rd_stack)
    (by simp only [erc20_lit0, erc20_lit32', erc20_lit64, hfromClean, transferFromSenderClean,
          transferFromInnerMem, transferFromInnerSlot, transferFromOuterMem, hkA,
          transferFromCurrentAllowanceWord_eq (A := A) (g := g), hltA]; decide) r0
  have r1 := r1.erc20Cast
    (stk' := [transferFromCurrentAllowanceWord (initState σ g A I) I, ⟨0⟩,
      transferFromValueWord I, transferFromToWord I, transferFromFromWord I, ⟨204⟩, sel])
    (mem' := allowanceOuterHashMem (transferFromFromWord I) (transferFromSenderWord I))
    (by simp only [rd_block, erc20_lit0, erc20_lit32', erc20_lit64, hfromClean,
          transferFromSenderClean, transferFromInnerMem, transferFromInnerSlot,
          transferFromOuterMem, hkA, transferFromCurrentAllowanceWord_eq (A := A) (g := g)])
    (by simp only [rd_block, erc20_lit0, erc20_lit32', erc20_lit64, hfromClean,
          transferFromSenderClean, transferFromInnerMem, transferFromInnerSlot,
          transferFromOuterMem]) rfl
  obtain ⟨_, _, r2⟩ := erc20_block_805_fallthrough (by rd_stack)
    (by simp only [erc20_lit0, erc20_lit32', erc20_lit64, hfromClean,
          allowanceOuterHashMem_writeBalanceSlot, hkF,
          transferFromFromBalanceWord_eq (A := A) (g := g), hltB]; decide) r1
  obtain ⟨_, _, _, _, _, r3⟩ := erc20ErrorInsufficientBalance (by simp [rd_block]) (by jump_dest)
    (erc20_block_874 (by rd_stack) r2)
  exact erc20_block_923 (by rd_stack) r3

theorem erc20TransferFromBodyCore
    {σ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = erc20Bytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0x23, 0xb8, 0x72, 0xdd]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD fork erc20Bytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨178⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork erc20Config erc20Contract
      σ g A I := by
  have hsz4 := erc20TransferFromSelector_size hsel
  have hd := erc20Dispatch_transferFrom (cd := I.calldata) hsel
  let evmS := initState σ (Sat256.ofUInt256 g) A I
  by_cases hsz100 : 100 ≤ I.calldata.size
  · by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · by_cases hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus
      · by_cases hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus
        · have hdec := erc20Decode_transferFrom_ok (I := I)
            hsz100 hbig hcanonFrom hcanonTo
          by_cases hallowance : (transferFromValueWord I).toNat ≤
              (transferFromCurrentAllowanceWord
                (initState σ (Sat256.ofUInt256 g) A I) I).toNat
          · by_cases hbalance : (transferFromValueWord I).toNat ≤
                (transferFromFromBalanceWord
                  (initState σ (Sat256.ofUInt256 g) A I) I).toNat
            · by_cases hperm : I.perm = true
              swap
              · -- static mode: both sides halt at the allowance debit
                have hpf : I.perm = false := by simpa using hperm
                have hbody := erc20TransferFromBodyStatic (fork := fork) evmS I
                  (by simp only [evmS, initState]; exact hwv)
                  (by simpa [evmS] using hallowance)
                  (by simpa [evmS] using hbalance)
                  (by simp only [evmS, initState]; exact hpf)
                exact (erc20TransferFromX_static
                    (g := Sat256.ofUInt256 g) hsz100 hsize hbig hcanonFrom hcanonTo hallowance
                    hbalance hpf hreach)
                  |>.reEquivStaticHalt hcode hd hdec hbody
              by_cases hbalanceDebit : (transferFromValueWord I).toNat ≤
                (transferFromFromBalanceWord
                  (transferFromAfterAllowanceState
                    (initState σ (Sat256.ofUInt256 g) A I) I) I).toNat
              · by_cases hfit :
                transferFromNewToNat
                    (initState σ (Sat256.ofUInt256 g) A I) I <
                  UInt256.size
                · have hbody := erc20TransferFromBodyReturns (fork := fork) (hperm := hperm) evmS I
                      (by simp only [evmS, initState]; exact hwv)
                      (by simpa [evmS] using hallowance)
                      (by simpa [evmS] using hbalance)
                      (by simpa [evmS] using hbalanceDebit)
                      (by simpa [evmS] using hfit)
                  exact (erc20X_transferFrom (g := Sat256.ofUInt256 g)
                    hsz100 hsize hbig hperm hcanonFrom hcanonTo hallowance hbalance
                    hbalanceDebit hfit
                    hreach)
                  |>.reEquivExecutionGen hcode hd hdec hbody
                    (by simp [evmS, transferFromPostState, transferFromAfterBalanceState,
                      transferFromAfterAllowanceState, transferFromAllowanceSlot,
                      transferFromAllowanceSlotI, initState, storageStore_accountMap])
                    (returnEquiv_of_encode boolTrueReturnEncoding)
                · have hover :
                    UInt256.size ≤
                      transferFromNewToNat
                        (initState σ (Sat256.ofUInt256 g) A I) I := by
                    omega
                  have hbody := erc20TransferFromBodyReverts_overflow (fork := fork) (hperm := hperm) evmS I
                      (by simp only [evmS, initState]; exact hwv)
                      (by simpa [evmS] using hallowance)
                      (by simpa [evmS] using hbalance)
                      (by simpa [evmS] using hbalanceDebit)
                      (by simpa [evmS] using hover)
                  exact (erc20TransferFromX_overflow (g := Sat256.ofUInt256 g)
                    hsz100 hsize hbig hperm hcanonFrom hcanonTo hallowance hbalance
                    hbalanceDebit hover
                    hreach)
                  |>.reEquivExecutionRevert hcode hd hdec hbody
              · have hltDebit :
                  (transferFromFromBalanceWord
                    (transferFromAfterAllowanceState
                      (initState σ (Sat256.ofUInt256 g) A I) I) I).toNat <
                    (transferFromValueWord I).toNat := by
                  omega
                have hbody := erc20TransferFromBodyReverts_balanceDebit (fork := fork) (hperm := hperm) evmS I
                  (by simp only [evmS, initState]; exact hwv)
                  (by simpa [evmS] using hallowance)
                  (by simpa [evmS] using hbalance)
                  (by simpa [evmS] using hltDebit)
                exact (erc20TransferFromX_balanceDebitUnderflow (g := Sat256.ofUInt256 g)
                    hsz100 hsize hbig hperm hcanonFrom hcanonTo hallowance hbalance hltDebit
                    hreach)
                  |>.reEquivExecutionRevert hcode hd hdec hbody
            · have hlt :
                (transferFromFromBalanceWord
                    (initState σ (Sat256.ofUInt256 g) A I) I).toNat <
                  (transferFromValueWord I).toNat := by
                omega
              have hbody := erc20TransferFromBodyReverts_balance (fork := fork) evmS I
                (by simp only [evmS, initState]; exact hwv)
                (by simpa [evmS] using hallowance)
                (by simpa [evmS] using hlt)
              exact (erc20TransferFromX_insufficientBalance (g := Sat256.ofUInt256 g)
                  hsz100 hsize hbig hcanonFrom hcanonTo hallowance hlt hreach)
                |>.reEquivExecutionRevert hcode hd hdec hbody
          · have hlt :
              (transferFromCurrentAllowanceWord
                  (initState σ (Sat256.ofUInt256 g) A I) I).toNat <
                (transferFromValueWord I).toNat := by
              omega
            have hbody := erc20TransferFromBodyReverts_allowance (fork := fork) evmS I
              (by simp only [evmS, initState]; exact hwv)
              (by simpa [evmS] using hlt)
            exact (erc20TransferFromX_insufficientAllowance (g := Sat256.ofUInt256 g)
                hsz100 hsize hbig hcanonFrom hcanonTo hlt hreach)
              |>.reEquivExecutionRevert hcode hd hdec hbody
        · have hdec := erc20Decode_transferFrom_none_noncanon_to (I := I)
            hsz100 hbig hcanonFrom hcanonTo
          have hnc : UInt256.eq (transferFromToWord I)
              (UInt256.land (transferFromToWord I) erc20AddrMask) = ⟨0⟩ :=
            uInt256_eq_zero_of_ne (fun he => hcanonTo (solcAddrCanonical_of_clean he))
          exact (erc20TransferFromX_noncanon_to (g := Sat256.ofUInt256 g)
              hsz100 hsize hbig hcanonFrom hnc hreach)
            |>.reEquivDecodingFailed hcode hd hdec
      · have hdec := erc20Decode_transferFrom_none_noncanon_from (I := I)
          hsz100 hbig hcanonFrom
        have hnc : UInt256.eq (transferFromFromWord I)
            (UInt256.land (transferFromFromWord I) erc20AddrMask) = ⟨0⟩ :=
          uInt256_eq_zero_of_ne (fun he => hcanonFrom (solcAddrCanonical_of_clean he))
        exact (erc20TransferFromX_noncanon_from (g := Sat256.ofUInt256 g)
            hsz100 hsize hbig hnc hreach)
          |>.reEquivDecodingFailed hcode hd hdec
    · have hbigge : 2 ^ 255 + 4 ≤ I.calldata.size := by omega
      have hdec := erc20Decode_transferFrom_none_huge (I := I) hbigge
      exact (erc20TransferFromX_hugearg (g := Sat256.ofUInt256 g)
          hsz4 hsize hbigge hreach)
        |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 100 := by omega
    have hdec := erc20Decode_transferFrom_none_short (I := I) hsz4 hshort
    exact (erc20TransferFromX_shortarg (g := Sat256.ofUInt256 g)
        hsz4 hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hd hdec
