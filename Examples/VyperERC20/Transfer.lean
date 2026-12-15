import Reasoning.WordArithmetic
import Examples.VyperERC20.Approve
import Reasoning.Initcode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace VyperERC20

/-! ## Source side for `transfer(address,uint256)` under the Vyper storage layout -/

abbrev transferToWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 4

abbrev transferValueWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 36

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

abbrev transferStoreFromBalance (evm : EVM.State) (I : ExecutionEnv) : Store :=
  (transferStore I).insert "fromBalance" (transferFromBalanceValue evm)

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

abbrev transferStoreToBalance (evm : EVM.State) (I : ExecutionEnv) : Store :=
  (transferStoreFromBalance evm I).insert "toBalance" (transferToBalanceValue evm I)

def transferNewToNat (evm : EVM.State) (I : ExecutionEnv) : ℕ :=
  (transferToBalanceWord evm I).toNat + (transferValueWord I).toNat

def transferNewToWord (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat (transferNewToNat evm I)

abbrev transferNewToValue (evm : EVM.State) (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (transferNewToNat evm I))

abbrev transferStoreNewToBalance (evm : EVM.State) (I : ExecutionEnv) : Store :=
  (transferStoreToBalance evm I).insert "newToBalance" (transferNewToValue evm I)

def transferPostState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  Stele.EVM.storageStore (transferAfterDebitState evm I) evm.executionEnv.codeOwner
    (transferToSlot I) (transferNewToWord evm I)

theorem transferNewToWord_toNat (evm : EVM.State) (I : ExecutionEnv)
    (hfit : transferNewToNat evm I < UInt256.size) :
    (transferNewToWord evm I).toNat = transferNewToNat evm I := by
  unfold transferNewToWord
  exact ulit_toNat' _ hfit

theorem erc20Decode_transfer_ok {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size)
    (hcanon : (transferToWord I).toNat < EVM.addressModulus) :
    decodeCalldataWithMode DecodeMode.vyper (transferTransition.params.map Param.name)
      (transitionSignature transferTransition).paramTypes I.calldata = some (transferStore I) := by
  show decodeCalldataWithMode DecodeMode.vyper ["to", "value"] [addr, uint256] I.calldata = _
  simpa [addr, uint256, abiUInt256, transferStore, transferToValue, transferValueValue,
    transferToWord, transferValueWord, calldataWord]
    using! decodeCalldataWithMode_vyper_addr_uint256_ok
      (cd := I.calldata) (x := "to") (y := "value") hsz68 hcanon

theorem erc20Decode_transfer_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 68) :
    decodeCalldataWithMode DecodeMode.vyper (transferTransition.params.map Param.name)
      (transitionSignature transferTransition).paramTypes I.calldata = none := by
  show decodeCalldataWithMode DecodeMode.vyper ["to", "value"] [addr, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256]
    using! decodeCalldataWithMode_vyper_addr_uint256_none_short
      (cd := I.calldata) (x := "to") (y := "value") hsz4 hshort

theorem erc20Decode_transfer_none_noncanon {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size)
    (hnc : ¬ (transferToWord I).toNat < EVM.addressModulus) :
    decodeCalldataWithMode DecodeMode.vyper (transferTransition.params.map Param.name)
      (transitionSignature transferTransition).paramTypes I.calldata = none := by
  show decodeCalldataWithMode DecodeMode.vyper ["to", "value"] [addr, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256, calldataWord, transferToWord]
    using! decodeCalldataWithMode_vyper_addr_uint256_none_noncanon
      (cd := I.calldata) (x := "to") (y := "value") hsz68 hnc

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

theorem transferStoreFromBalance_fromBalance (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreFromBalance evm I).get? "fromBalance" =
      some (transferFromBalanceValue evm) := by
  rw [transferStoreFromBalance, store_get_self]

theorem transferStoreFromBalance_value (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreFromBalance evm I).get? "value" = some (transferValueValue I) := by
  rw [transferStoreFromBalance, store_get_ne _ _ (by decide), transferStore_value]

theorem transferStoreFromBalance_to (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreFromBalance evm I).get? "to" = some (transferToValue I) := by
  rw [transferStoreFromBalance, store_get_ne _ _ (by decide), transferStore_to]

theorem transferStoreFromBalance_to_getElem? (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreFromBalance evm I)["to"]? = some (transferToValue I) := by
  rw [← Std.HashMap.get?_eq_getElem?, transferStoreFromBalance_to]

theorem transferStoreFromBalance_balanceOf (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreFromBalance evm I).get? "balanceOf" = none := by
  rw [transferStoreFromBalance, store_get_ne _ _ (by decide), transferStore_balanceOf]

theorem transferStoreToBalance_toBalance (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreToBalance evm I).get? "toBalance" =
      some (transferToBalanceValue evm I) := by
  rw [transferStoreToBalance, store_get_self]

theorem transferStoreToBalance_value (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreToBalance evm I).get? "value" = some (transferValueValue I) := by
  rw [transferStoreToBalance, store_get_ne _ _ (by decide), transferStoreFromBalance_value]

theorem transferStoreNewToBalance_newToBalance (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreNewToBalance evm I).get? "newToBalance" =
      some (transferNewToValue evm I) := by
  rw [transferStoreNewToBalance, store_get_self]

theorem transferStoreNewToBalance_to (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreNewToBalance evm I).get? "to" = some (transferToValue I) := by
  rw [transferStoreNewToBalance, store_get_ne _ _ (by decide), transferStoreToBalance,
    store_get_ne _ _ (by decide), transferStoreFromBalance_to]

theorem transferStoreNewToBalance_to_getElem? (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreNewToBalance evm I)["to"]? = some (transferToValue I) := by
  rw [← Std.HashMap.get?_eq_getElem?, transferStoreNewToBalance_to]

theorem transferStoreNewToBalance_value (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreNewToBalance evm I).get? "value" = some (transferValueValue I) := by
  rw [transferStoreNewToBalance, store_get_ne _ _ (by decide), transferStoreToBalance_value]

theorem transferStoreNewToBalance_balanceOf (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreNewToBalance evm I).get? "balanceOf" = none := by
  rw [transferStoreNewToBalance, store_get_ne _ _ (by decide), transferStoreToBalance,
    store_get_ne _ _ (by decide), transferStoreFromBalance_balanceOf]

theorem evalExpr_transfer_sender (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config { contract := erc20Contract, locals := transferStore I } evm
      sender = .ok (.address evm.executionEnv.source) := by
  simp [sender, ERC20.sender, evalExpr?, envValue, pure]

theorem evalExpr_transfer_to (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config { contract := erc20Contract, locals := transferStore I } evm
      (.var "to") = .ok (transferToValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStore_to]

theorem evalExpr_transfer_to_fromBalance (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferStoreFromBalance evm I } evm'
      (.var "to") = .ok (transferToValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStoreFromBalance_to]

theorem evalExpr_transfer_to_newToBalance (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferStoreNewToBalance evm I } evm'
      (.var "to") = .ok (transferToValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStoreNewToBalance_to]

theorem evalExpr_transfer_value (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config { contract := erc20Contract, locals := transferStore I } evm
      (.var "value") = .ok (transferValueValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStore_value]

theorem evalExpr_transfer_value_newToBalance (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferStoreNewToBalance evm I } evm'
      (.var "value") = .ok (transferValueValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStoreNewToBalance_value]

/-- The `Transfer(msg.sender, to, value)` event arguments of the shared ERC20 spec. -/
theorem evalExprs_transfer_event (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExprs? vyperERC20Config
      { contract := erc20Contract, locals := transferStoreNewToBalance evm I } evm'
      [ERC20.sender, .var "to", .var "value"]
      = .ok [.address evm'.executionEnv.source, transferToValue I, transferValueValue I] := by
  simp [evalExprs?, evalExpr_transfer_to_newToBalance, evalExpr_transfer_value_newToBalance,
    ERC20.sender, evalExpr?, envValue, EvalResult.bind, bind, pure]

def transferSenderEvaledRef (evm : EVM.State) : EvaledStorageRef :=
  { base := "balanceOf", steps := [.mindex (.address evm.executionEnv.source)] }

theorem evalStorageRef_transfer_sender_balance (evm : EVM.State) (I : ExecutionEnv) :
    evalStorageRef vyperERC20Config { contract := erc20Contract, locals := transferStore I } evm
      (balanceOfRef sender) = .ok (transferSenderEvaledRef evm) := by
  simp [evalStorageRef, evalStorageRefStep, balanceOfRef, ERC20.balanceOfRef, sender, ERC20.sender,
    envValue, transferSenderEvaledRef, valueToKey?, EvalResult.seqList, EvalResult.bind,
    EvalResult.ofOption, bind, pure, evalExpr?]

theorem evalExpr_transfer_sender_balance (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config { contract := erc20Contract, locals := transferStore I } evm
      (.storage (balanceOfRef sender)) = .ok (transferFromBalanceValue evm) := by
  rw [evalExpr_storage_vyper_scalar (hbackend := rfl) (hcheck := by rfl) (t := .int uint256Int)
    (hbase := transferStore_balanceOf I)
    (her := evalStorageRef_transfer_sender_balance evm I)
    (hty := by simp [storageTypeAt?, transferSenderEvaledRef, erc20Contract,
       ERC20.erc20StorageDecls, uint256Storage, ERC20.uint256Storage, storageTypeStep?])
    (hloc := vyperERC20Config_storage_balanceOf (.address evm.executionEnv.source))]
  erw [storageLocLoad_uint256]
  simp [transferSenderEvaledRef, transferSenderSlot, transferFromBalanceWord]

theorem evalStorageRef_transfer_sender_balance_fromBalance
    (evm : EVM.State) (I : ExecutionEnv) :
    evalStorageRef vyperERC20Config
      { contract := erc20Contract, locals := transferStoreFromBalance evm I } evm
      (balanceOfRef sender) = .ok (transferSenderEvaledRef evm) := by
  simp [evalStorageRef, evalStorageRefStep, balanceOfRef, ERC20.balanceOfRef, sender, ERC20.sender,
    envValue, transferSenderEvaledRef, valueToKey?, EvalResult.seqList, EvalResult.bind,
    EvalResult.ofOption, bind, pure, evalExpr?]

def transferToEvaledRef (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "balanceOf",
    steps := [.mindex (.address (AccountAddress.ofNat (transferToWord I).toNat))] }

theorem evalStorageRef_transfer_to_balance_fromBalance
    (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalStorageRef vyperERC20Config
      { contract := erc20Contract, locals := transferStoreFromBalance evm I } evm'
      (balanceOfRef (.var "to")) = .ok (transferToEvaledRef I) := by
  simp [evalStorageRef, evalStorageRefStep, balanceOfRef, ERC20.balanceOfRef, transferToEvaledRef,
    transferToValue, valueToKey?, EvalResult.seqList, EvalResult.bind, EvalResult.ofOption,
    bind, pure, evalExpr_transfer_to_fromBalance]

theorem evalStorageRef_transfer_to_balance_newToBalance
    (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalStorageRef vyperERC20Config
      { contract := erc20Contract, locals := transferStoreNewToBalance evm I } evm'
      (balanceOfRef (.var "to")) = .ok (transferToEvaledRef I) := by
  simp [evalStorageRef, evalStorageRefStep, balanceOfRef, ERC20.balanceOfRef, transferToEvaledRef,
    transferToValue, valueToKey?, EvalResult.seqList, EvalResult.bind, EvalResult.ofOption,
    bind, pure, evalExpr_transfer_to_newToBalance]

theorem evalExpr_transfer_require_from_true (evm : EVM.State) (I : ExecutionEnv)
    (henough : (transferValueWord I).toNat ≤ (transferFromBalanceWord evm).toNat) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferStoreFromBalance evm I } evm
      (.binary .ge (.var "fromBalance") (.var "value")) = .ok (.bool true) := by
  simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [transferStoreFromBalance_fromBalance, transferStoreFromBalance_value]
  simp [evalBinaryOp?, transferFromBalanceValue, transferValueValue]
  exact henough

theorem evalExpr_transfer_require_from_false (evm : EVM.State) (I : ExecutionEnv)
    (hlt : (transferFromBalanceWord evm).toNat < (transferValueWord I).toNat) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferStoreFromBalance evm I } evm
      (.binary .ge (.var "fromBalance") (.var "value")) = .ok (.bool false) := by
  simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [transferStoreFromBalance_fromBalance, transferStoreFromBalance_value]
  simp [evalBinaryOp?, transferFromBalanceValue, transferValueValue]
  omega

theorem evalExpr_transfer_debit (evm : EVM.State) (I : ExecutionEnv)
    (henough : (transferValueWord I).toNat ≤ (transferFromBalanceWord evm).toNat) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferStoreFromBalance evm I } evm
      (.binary .sub (.var "fromBalance") (.var "value")) =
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
  simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [transferStoreFromBalance_fromBalance, transferStoreFromBalance_value]
  simp [evalBinaryOp?, transferFromBalanceValue, transferValueValue, hsub, htoNat]
  exact hsub

theorem transferAssignSender (evm : EVM.State) (I : ExecutionEnv) :
    assignStorageRef? vyperERC20Config
      { contract := erc20Contract, locals := transferStoreFromBalance evm I } evm
      .storage (balanceOfRef sender) (.int (Int.ofNat (transferDebitWord evm I).toNat)) =
        .ok ({ contract := erc20Contract, locals := transferStoreFromBalance evm I },
          transferAfterDebitState evm I) := by
  simp only [balanceOfRef]
  apply assignStorageRef_storage_vyper_scalar (hbackend := rfl) (hcheck := by rfl)
      (hleaf := Or.inl ⟨_, rfl⟩) (ty := uint256Storage)
      (hbase := transferStoreFromBalance_balanceOf evm I)
      (her := evalStorageRef_transfer_sender_balance_fromBalance evm I)
      (hty := by simp [storageTypeAt?, transferSenderEvaledRef, erc20Contract,
         ERC20.erc20StorageDecls, uint256Storage, ERC20.uint256Storage, storageTypeStep?])
      (hloc := vyperERC20Config_storage_balanceOf (.address evm.executionEnv.source))
  erw [storageLocStore_uint256]
  simp [transferAfterDebitState, transferSenderSlot]

theorem evalExpr_transfer_to_balance (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferStoreFromBalance evm I }
      (transferAfterDebitState evm I) (.storage (balanceOfRef (.var "to"))) =
        .ok (transferToBalanceValue evm I) := by
  rw [evalExpr_storage_vyper_scalar (hbackend := rfl) (hcheck := by rfl) (t := .int uint256Int)
    (hbase := transferStoreFromBalance_balanceOf evm I)
    (her := evalStorageRef_transfer_to_balance_fromBalance evm (transferAfterDebitState evm I) I)
    (hty := by simp [storageTypeAt?, transferToEvaledRef, erc20Contract,
       ERC20.erc20StorageDecls, uint256Storage, ERC20.uint256Storage, storageTypeStep?])
    (hloc := vyperERC20Config_storage_balanceOf
      (.address (AccountAddress.ofNat (transferToWord I).toNat)))]
  erw [storageLocLoad_uint256]
  simp [transferToEvaledRef, transferToSlot, transferToBalanceWord, transferAfterDebit_codeOwner]

theorem evalExpr_transfer_newToBalance (evm : EVM.State) (I : ExecutionEnv)
    (hfit : transferNewToNat evm I < UInt256.size) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferStoreToBalance evm I }
      (transferAfterDebitState evm I)
      (ERC20.valueInUInt256 (.binary .add (.var "toBalance") (.var "value"))) =
        .ok (transferNewToValue evm I) := by
  have hlt : ¬ Int.ofNat (transferNewToNat evm I) ≥ (2 : Int) ^ 256 := by
    exact not_le.mpr (Int.ofNat_lt.mpr (by simpa [UInt256.size] using hfit))
  have hnonneg : ¬ Int.ofNat (transferNewToNat evm I) < 0 := by
    exact not_lt_of_ge (Int.ofNat_nonneg _)
  simp only [ERC20.valueInUInt256, evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [transferStoreToBalance_toBalance, transferStoreToBalance_value]
  simp [evalBinaryOp?, transferToBalanceValue, transferValueValue, transferNewToValue,
    transferNewToNat, uint256Int, ERC20.uint256Int, hlt, hnonneg]
  constructor
  · exact Int.add_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)
  · have hfitNat :
        (transferToBalanceWord evm I).toNat + (transferValueWord I).toNat < 2 ^ 256 := by
      simpa [transferNewToNat, UInt256.size] using hfit
    exact Int.ofNat_lt.mpr hfitNat

theorem evalExpr_transfer_newToBalance_revert (evm : EVM.State) (I : ExecutionEnv)
    (hover : UInt256.size ≤ transferNewToNat evm I) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferStoreToBalance evm I }
      (transferAfterDebitState evm I)
      (ERC20.valueInUInt256 (.binary .add (.var "toBalance") (.var "value"))) = .revert := by
  have hge : Int.ofNat (transferNewToNat evm I) ≥ (2 : Int) ^ 256 := by
    rw [UInt256.size] at hover
    exact Int.ofNat_le.mpr hover
  simp only [ERC20.valueInUInt256, evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [transferStoreToBalance_toBalance, transferStoreToBalance_value]
  simp [evalBinaryOp?, transferToBalanceValue, transferValueValue, transferNewToValue,
    transferNewToNat, uint256Int, ERC20.uint256Int]
  intro _
  simpa [transferNewToNat] using hge

theorem evalExpr_transfer_newToBalance_var (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferStoreNewToBalance evm I }
      (transferAfterDebitState evm I) (.var "newToBalance") =
        .ok (transferNewToValue evm I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStoreNewToBalance_newToBalance]

theorem transferAssignTo (evm : EVM.State) (I : ExecutionEnv)
    (hfit : transferNewToNat evm I < UInt256.size) :
    assignStorageRef? vyperERC20Config
      { contract := erc20Contract, locals := transferStoreNewToBalance evm I }
      (transferAfterDebitState evm I) .storage (balanceOfRef (.var "to"))
      (transferNewToValue evm I) =
        .ok ({ contract := erc20Contract, locals := transferStoreNewToBalance evm I },
          transferPostState evm I) := by
  have hbase := transferStoreNewToBalance_balanceOf evm I
  have her :=
    evalStorageRef_transfer_to_balance_newToBalance evm (transferAfterDebitState evm I) I
  have hty :
      storageTypeAt? erc20Contract.storage (transferToEvaledRef I) =
        some (.elem (.int uint256Int)) := by
    simp [storageTypeAt?, transferToEvaledRef, erc20Contract,
      ERC20.erc20StorageDecls, uint256Storage, ERC20.uint256Storage, storageTypeStep?]
  have hloc :
      vyperERC20Config.storageBackend.locate? (transferToEvaledRef I)
        = some (.leaf (vyperUint256Loc (transferToSlot I))) := by
    simpa [transferToEvaledRef, transferToSlot] using
      vyperERC20Config_storage_balanceOf
        (.address (AccountAddress.ofNat (transferToWord I).toNat))
  simp only [balanceOfRef]
  refine assignStorageRef_storage_vyper_scalar
    (cfg := vyperERC20Config)
    (stele := { contract := erc20Contract, locals := transferStoreNewToBalance evm I })
    (evm := transferAfterDebitState evm I)
    (evm' := transferPostState evm I)
    (slot := { base := "balanceOf", steps := [.mindex (.var "to")] })
    (er := transferToEvaledRef I)
    (ty := uint256Storage)
    (loc := vyperUint256Loc (transferToSlot I))
    (hbackend := rfl) (hcheck := by rfl)
    (n := Int.ofNat (transferNewToNat evm I))
    hbase her hty hloc (Or.inl ⟨_, rfl⟩) ?_
  rw [← transferNewToWord_toNat evm I hfit]
  erw [storageLocStore_uint256]
  simp [transferPostState, transferToSlot, transferAfterDebit_codeOwner]

theorem erc20TransferBodyReturns (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (henough : (transferValueWord I).toNat ≤ (transferFromBalanceWord evm).toNat)
    (hfit : transferNewToNat evm I < UInt256.size)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork vyperERC20Config erc20Contract evm (transferStore I)
      transferTransition.body
      (.returned { contract := erc20Contract, locals := transferStoreNewToBalance evm I }
        (transferPostState evm I) (some [(.bool true)])) := by
  refine ExecFuncBody.execBlockRet ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transfer_sender_balance evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transfer_require_from_true evm I henough)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr hperm)
      (evalExpr_transfer_debit evm I henough) (transferAssignSender evm I)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transfer_to_balance evm I)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transfer_newToBalance evm I hfit)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa [transferAfterDebitState] using hperm))
      (evalExpr_transfer_newToBalance_var evm I)
      (transferAssignTo evm I hfit)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.emit
      (hperm := by simpa [transferPostState, transferAfterDebitState] using hperm)
      (evalExprs_transfer_event evm (transferPostState evm I) I)) ?_
  exact ExecBlock.consReturn (ExecStmt.return (by simp [evalExprs?, evalExpr?, EvalResult.bind, bind, pure]))

/-- Static mode: the body halts at its first storage write (the sender debit). -/
theorem erc20TransferBodyStatic (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (henough : (transferValueWord I).toNat ≤ (transferFromBalanceWord evm).toNat)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork vyperERC20Config erc20Contract evm (transferStore I)
      transferTransition.body .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transfer_sender_balance evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transfer_require_from_true evm I henough)) ?_
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (evalExpr_transfer_debit evm I henough) (transferAssignSender evm I)
      hperm)

theorem erc20TransferBodyReverts_insufficient (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hlt : (transferFromBalanceWord evm).toNat < (transferValueWord I).toNat) :
    ExecTransitionBody fork vyperERC20Config erc20Contract evm (transferStore I)
      transferTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transfer_sender_balance evm I)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (evalExpr_transfer_require_from_false evm I hlt))

theorem erc20TransferBodyReverts_overflow (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (henough : (transferValueWord I).toNat ≤ (transferFromBalanceWord evm).toNat)
    (hover : UInt256.size ≤ transferNewToNat evm I)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork vyperERC20Config erc20Contract evm (transferStore I)
      transferTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transfer_sender_balance evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transfer_require_from_true evm I henough)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr hperm)
      (evalExpr_transfer_debit evm I henough) (transferAssignSender evm I)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transfer_to_balance evm I)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.letDeclRevert (evalExpr_transfer_newToBalance_revert evm I hover))

/-! ## Bytecode side: dispatch and the block summaries of `transfer` -/

def transferSelectorWord : UInt256 :=
  ⟨0xa9059cbb⟩

/-- Memory after the dispatcher's lookup of bucket 3 (`transfer(address,uint256)`). -/
def transferDispatchMem : ByteArray :=
  vyperERC20DispatchMem 3

theorem transferDispatchMem_size : transferDispatchMem.size = 32 := by
  decide +kernel

theorem transferFromBalanceWord_initState {σ A I} {g : Sat256} :
    Stele.EVM.storageLoad (initState σ g A I) I.codeOwner
        (transferSenderSlotI I) =
      transferFromBalanceWord (initState σ g A I) := by
  simp [transferFromBalanceWord, transferSenderSlot, transferSenderSlotI, initState]

theorem transferToBalanceWord_afterSenderStore_initState {σ A I} {g : Sat256} :
    Stele.EVM.storageLoad
        (Stele.EVM.storageStore (initState σ g A I) I.codeOwner
          (transferSenderSlotI I)
          (transferDebitWord (initState σ g A I) I))
        I.codeOwner (transferToSlot I) =
      transferToBalanceWord (initState σ g A I) I := by
  simp [transferToBalanceWord, transferAfterDebitState, transferSenderSlot, transferSenderSlotI,
    initState]

def transferSenderBalanceRaw (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  Option.option (⟨0⟩ : UInt256)
    (fun ac => ac.storage.getD (transferSenderSlotI I) ⟨0⟩)
    (σ.get? I.codeOwner)

def transferToBalanceRawAfterDebit (σ : AccountMap) (I : ExecutionEnv) (debit : UInt256) :
    UInt256 :=
  Option.option (⟨0⟩ : UInt256)
    (fun ac => ac.storage.getD (transferToSlot I) ⟨0⟩)
    ((sstoreAccountMap I.codeOwner σ (transferSenderSlotI I) debit).get? I.codeOwner)

theorem transferSenderBalanceRaw_initState {σ A I} {g : Sat256} :
    transferSenderBalanceRaw σ I =
      transferFromBalanceWord (initState σ g A I) := by
  simpa [transferSenderBalanceRaw, transferFromBalanceWord, transferSenderSlot,
    transferSenderSlotI, initState, Stele.EVM.storageLoad, State.lookupAccount,
    Account.lookupStorage] using
    (transferFromBalanceWord_initState
      (σ := σ) (A := A) (I := I) (g := g))

theorem transferToBalanceRawAfterDebit_initState {σ A I} {g : Sat256} :
    transferToBalanceRawAfterDebit σ I
        (transferDebitWord (initState σ g A I) I) =
      transferToBalanceWord (initState σ g A I) I := by
  simpa [transferToBalanceRawAfterDebit, transferToBalanceWord_afterSenderStore_initState,
    Stele.EVM.storageLoad, State.lookupAccount, Account.lookupStorage,
    storageStore_accountMap]
    using! (transferToBalanceWord_afterSenderStore_initState
      (σ := σ) (A := A) (I := I) (g := g))

/-- The sender-debit block (pc 106) up to its `SSTORE`, which halts in static mode: the first
    steps of the generated summary `vyperERC20_block_106_fallthrough`. -/
theorem transferStatic106 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256}
    {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hperm : ee.perm = false)
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 106) (x0 :: x1 :: x2 :: x3 :: R) mem aw
      rdata σ k C) :
    RDstatic fork vyperERC20Bytecode g s0 := by
  let r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code (t := 24) rfl).drop 58 106 rfl
  have r1 := r0.swap1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  exact RD.sstoreStatic r5 hperm d5.head (by evm_ov)

/-- The checked subtraction of the sender debit does not underflow. -/
theorem transferDebit_raw {σ A I} {g : Sat256}
    (henough : (transferValueWord I).toNat ≤
      (transferFromBalanceWord (initState σ g A I)).toNat) :
    UInt256.sub (transferSenderBalanceRaw σ I) (transferValueWord I) =
      transferDebitWord (initState σ g A I) I := by
  rw [transferSenderBalanceRaw_initState (A := A) (g := g)]
  apply u256_inj
  rw [usub_toNat henough]
  unfold transferDebitWord
  exact (ulit_toNat' _ (lt_of_le_of_lt (Nat.sub_le _ _)
    (transferFromBalanceWord (initState σ g A I)).val.isLt)).symm

/-- The dispatcher, guards and the balance check of `transfer`, up to the sender debit (pc 106):
    `k` continues from there with the memory and the stack the summaries leave. -/
theorem erc20X_transferTo106 {σ A I} {g : Sat256} {P : Prop}
    (hwv : I.weiValue = ⟨0⟩)
    (hsz68 : 68 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (henough : (transferValueWord I).toNat ≤
      (transferFromBalanceWord (initState σ g A I)).toNat)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨24⟩
      [transferSelectorWord] transferDispatchMem (UInt256.ofNat 1) ByteArray.empty σ k C)
    (k : ∀ aw k C, RD fork vyperERC20Bytecode I g (initState σ g A I) (UInt256.ofNat 106)
      [transferDebitWord (initState σ g A I) I, transferValueWord I, transferSenderBalanceRaw σ I,
        transferSenderSlotI I, transferSelectorWord]
      ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.ofNat I.source.val).toByteArray.write 0
        ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.ofNat I.source.val).toByteArray.write 0
          ((transferToWord I).toByteArray.write 0 transferDispatchMem (UInt256.ofNat 64).toNat 32)
          (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)
        (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)
      aw ByteArray.empty σ k C → P) : P := by
  obtain ⟨_, _, r0⟩ := hreach
  have hT : (uInt256OfByteArray (I.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toNat <
      EVM.addressModulus := hcanonTo
  have hO := addrWord_canonical I.source
  have hen : (transferValueWord I).toNat ≤ (transferSenderBalanceRaw σ I).toNat := by
    rw [transferSenderBalanceRaw_initState (A := A) (g := g)]; exact henough
  have hgt : UInt256.gt (UInt256.sub (transferSenderBalanceRaw σ I) (transferValueWord I))
      (transferSenderBalanceRaw σ I) = ⟨0⟩ :=
    ugt_zero (by rw [usub_toNat hen]; exact Nat.sub_le _ _)
  have r1 := vyperERC20Blocks.vyperERC20_block_24_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20Blocks.vyperERC20_block_36_fallthrough (by rd_stack)
    (guard_ok hwv hsz68 hsize) r1
  have r3 := vyperERC20Blocks.vyperERC20_block_46_fallthrough (by rd_stack)
    (by exact u256_shiftRight160_zero_of_lt _ hT) r2
  obtain ⟨_, _, r4⟩ := vyperERC20Blocks.vyperERC20_block_57_fallthrough (by rd_stack)
    (by mem_simp [transferDispatchMem_size]; exact ult_zero hen) r3
  simp only [rd_block] at r4
  obtain ⟨_, _, r5⟩ := vyperERC20Blocks.vyperERC20_block_80_fallthrough (by rd_stack)
    (by
      mem_simp [transferDispatchMem_size]
      exact hgt) r4
  simp only [rd_block] at r5
  mem_simp [transferDispatchMem_size] at r5
  rw [show UInt256.sub (σ.get? I.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD
      (vyperMappingSlot (⟨0⟩ : UInt256) (.address I.source)) (⟨0⟩ : UInt256)))
      (uInt256OfByteArray (I.calldata.readBytes (UInt256.ofNat 36).toNat 32)) =
      transferDebitWord (initState σ g A I) I from transferDebit_raw henough] at r5
  exact k _ _ _ r5

open vyperERC20Blocks in
theorem erc20X_transferFromEntry {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true)
    (hsz68 : 68 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (henough : (transferValueWord I).toNat ≤
      (transferFromBalanceWord (initState σ g A I)).toNat)
    (hfit : transferNewToNat (initState σ g A I) I < UInt256.size)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨24⟩
      [transferSelectorWord] transferDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDret fork vyperERC20Bytecode g (initState σ g A I)
      (sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner σ (transferSenderSlotI I)
          (transferDebitWord (initState σ g A I) I))
        (transferToSlot I) (transferNewToWord (initState σ g A I) I))
      (UInt256.toByteArray (⟨1⟩ : UInt256)) := by
  refine erc20X_transferTo106 hwv hsz68 hsize hcanonTo henough hreach fun _ _ _ r5 => ?_
  let evm0 := initState σ g A I
  have hT : (uInt256OfByteArray (I.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toNat <
      EVM.addressModulus := hcanonTo
  have hto : transferToBalanceRawAfterDebit σ I (transferDebitWord evm0 I) =
      transferToBalanceWord evm0 I := transferToBalanceRawAfterDebit_initState
  have hfit' : (transferToBalanceRawAfterDebit σ I (transferDebitWord evm0 I)).toNat +
      (transferValueWord I).toNat < UInt256.size := by rw [hto]; exact hfit
  have hnew : transferToBalanceRawAfterDebit σ I (transferDebitWord evm0 I) + transferValueWord I =
      transferNewToWord evm0 I := by
    apply u256_inj
    rw [uadd_toNat, Nat.mod_eq_of_lt hfit', transferNewToWord_toNat evm0 I hfit, transferNewToNat,
      hto]
  have hcredit : UInt256.lt
      (transferToBalanceRawAfterDebit σ I (transferDebitWord evm0 I) + transferValueWord I)
      (transferToBalanceRawAfterDebit σ I (transferDebitWord evm0 I)) = ⟨0⟩ :=
    ult_zero (by rw [uadd_toNat, Nat.mod_eq_of_lt hfit']; exact Nat.le_add_right _ _)
  obtain ⟨_, _, r6⟩ := vyperERC20_block_106_fallthrough (by rd_stack) hperm
    (by mem_simp [transferDispatchMem_size]; exact hcredit) r5
  simp only [rd_block] at r6
  have r7 := vyperERC20_block_141 (by rd_stack) hperm r6
  mem_simp [transferDispatchMem_size] at r7
  rw [← hnew]
  exact r7

/-- Static mode: the run halts at the sender-debit `SSTORE`. -/
theorem erc20X_transferStatic {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hpf : I.perm = false)
    (hsz68 : 68 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (henough : (transferValueWord I).toNat ≤
      (transferFromBalanceWord (initState σ g A I)).toNat)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨24⟩
      [transferSelectorWord] transferDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDstatic fork vyperERC20Bytecode g (initState σ g A I) :=
  erc20X_transferTo106 hwv hsz68 hsize hcanonTo henough hreach fun _ _ _ r5 =>
    transferStatic106 (by rd_stack) hpf r5

theorem erc20TransferX_shortarg {σ A I} {g : Sat256}
    (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 68)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨24⟩
      [transferSelectorWord] transferDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev fork vyperERC20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  have r1 := vyperERC20Blocks.vyperERC20_block_24_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20Blocks.vyperERC20_block_36_taken (by rd_stack)
    (guard_short hsize (by decide) hshort) r1
  exact vyperERC20Blocks.vyperERC20_block_801 (by rd_stack) r2

theorem erc20TransferX_noncanon_to {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hsz68 : 68 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hnc : ¬ (transferToWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨24⟩
      [transferSelectorWord] transferDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev fork vyperERC20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  have r1 := vyperERC20Blocks.vyperERC20_block_24_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20Blocks.vyperERC20_block_36_fallthrough (by rd_stack)
    (guard_ok hwv hsz68 hsize) r1
  have r3 := vyperERC20Blocks.vyperERC20_block_46_taken (by rd_stack)
    (fun h => hnc (u256_lt_addressModulus_of_shiftRight160_zero _ h)) r2
  exact vyperERC20Blocks.vyperERC20_block_801 (by rd_stack) r3

theorem erc20TransferX_insufficient {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hsz68 : 68 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (hlt : (transferFromBalanceWord (initState σ g A I)).toNat <
      (transferValueWord I).toNat)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨24⟩
      [transferSelectorWord] transferDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev fork vyperERC20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  have hT : (uInt256OfByteArray (I.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toNat <
      EVM.addressModulus := hcanonTo
  have hO := addrWord_canonical I.source
  have hlt' : (transferSenderBalanceRaw σ I).toNat < (transferValueWord I).toNat := by
    rw [transferSenderBalanceRaw_initState (A := A) (g := g)]; exact hlt
  have r1 := vyperERC20Blocks.vyperERC20_block_24_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20Blocks.vyperERC20_block_36_fallthrough (by rd_stack)
    (guard_ok hwv hsz68 hsize) r1
  have r3 := vyperERC20Blocks.vyperERC20_block_46_fallthrough (by rd_stack)
    (by exact u256_shiftRight160_zero_of_lt _ hT) r2
  have hne : UInt256.lt (transferSenderBalanceRaw σ I) (transferValueWord I) ≠ ⟨0⟩ := by
    rw [ult_one hlt']; decide
  obtain ⟨_, _, r4⟩ := vyperERC20Blocks.vyperERC20_block_57_taken (by rd_stack)
    (by mem_simp [transferDispatchMem_size]; exact hne) r3
  exact vyperERC20Blocks.vyperERC20_block_801 (by rd_stack) r4

theorem erc20TransferX_overflow {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true)
    (hsz68 : 68 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (henough : (transferValueWord I).toNat ≤
      (transferFromBalanceWord (initState σ g A I)).toNat)
    (hover : UInt256.size ≤ transferNewToNat (initState σ g A I) I)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨24⟩
      [transferSelectorWord] transferDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev fork vyperERC20Bytecode g (initState σ g A I) := by
  refine erc20X_transferTo106 hwv hsz68 hsize hcanonTo henough hreach fun _ _ _ r5 => ?_
  have hT : (uInt256OfByteArray (I.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toNat <
      EVM.addressModulus := hcanonTo
  have hto : transferToBalanceRawAfterDebit σ I (transferDebitWord (initState σ g A I) I) =
      transferToBalanceWord (initState σ g A I) I := transferToBalanceRawAfterDebit_initState
  have hcredit : UInt256.lt
      (transferToBalanceRawAfterDebit σ I (transferDebitWord (initState σ g A I) I) +
        transferValueWord I)
      (transferToBalanceRawAfterDebit σ I (transferDebitWord (initState σ g A I) I)) = ⟨1⟩ := by
    rw [u256_add_comm]
    exact constructorCheckedAddOverflowLt _ (transferValueWord I) (by rw [hto]; exact hover)
  have hne : UInt256.lt
      (transferToBalanceRawAfterDebit σ I (transferDebitWord (initState σ g A I) I) +
        transferValueWord I)
      (transferToBalanceRawAfterDebit σ I (transferDebitWord (initState σ g A I) I)) ≠ ⟨0⟩ := by
    rw [hcredit]; decide
  obtain ⟨_, _, r6⟩ := vyperERC20Blocks.vyperERC20_block_106_taken (by rd_stack) hperm
    (by mem_simp [transferDispatchMem_size]; exact hne) r5
  exact vyperERC20Blocks.vyperERC20_block_801 (by rd_stack) r6

theorem erc20TransferSelector_size {I : ExecutionEnv}
    (hsel : ((⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    4 ≤ I.calldata.size :=
  calldata_size_ge_of_selIs I _ rfl hsel

theorem erc20X_transferReach {σ A I} {g : Sat256}
    (hcode : I.code = vyperERC20Bytecode)
    (hsel : ((⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨24⟩
      [transferSelectorWord] transferDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C := by
  have hword : solcSelectorWord I = transferSelectorWord := selectorWord_of_sel (by decide) hsel
  rw [← hword]
  exact vyperERC20Bucket 3 _ hcode (by rw [hword]; decide) (by decide +kernel)
    (Examples.VyperERC20.Bytecode.jumpdest_code rfl rfl)

theorem erc20Dispatch_transfer {cd : ByteArray}
    (hsel : ((⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg erc20Contract cd = some transferTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [ERC20.approveTransition, ERC20.totalSupplyTransition,
      transferFromTransition, ERC20.balanceOfTransition])
    (post := [ERC20.allowanceTransition])
    rfl rfl ?_ (by rw [selectorOf, vyperERC20TransferSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · rw [selectorOf, vyperERC20ApproveSelectorBytes, hcd]; decide
  · rw [selectorOf, vyperERC20TotalSupplySelectorBytes, hcd]; decide
  · rw [selectorOf, vyperERC20TransferFromSelectorBytes, hcd]; decide
  · rw [selectorOf, vyperERC20BalanceOfSelectorBytes, hcd]; decide

theorem erc20TransferBodyCore
    {σ A I} {g : UInt256}
    (hcode : I.code = vyperERC20Bytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsize : I.calldata.size < UInt256.size)
    (hsel : ((⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨24⟩
      [transferSelectorWord] transferDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    runtimeRefinementFor fork vyperERC20Config erc20Contract
      σ g A I := by
  have hsz4 := erc20TransferSelector_size hsel
  have hd := erc20Dispatch_transfer (cd := I.calldata) hsel
  let evmE := initState σ (Sat256.ofUInt256 g) A I
  let evmS := evmE
  have hFromBalance : transferFromBalanceWord evmE = transferFromBalanceWord evmS := rfl
  have hDebit : transferDebitWord evmE I = transferDebitWord evmS I := rfl
  have hToBalance : transferToBalanceWord evmE I = transferToBalanceWord evmS I := rfl
  have hNewToNat : transferNewToNat evmE I = transferNewToNat evmS I := rfl
  have hNewToWord : transferNewToWord evmE I = transferNewToWord evmS I := rfl
  by_cases hsz68 : 68 ≤ I.calldata.size
  · by_cases hcanonTo : (transferToWord I).toNat < EVM.addressModulus
    · have hdec0 := erc20Decode_transfer_ok (I := I) hsz68 hcanonTo
      have hdec :
          vyperERC20Config.externalABI.decodeCalldata?
            (transferTransition.params.map Param.name)
            (transitionSignature transferTransition).paramTypes I.calldata =
              some (transferStore I) := by
        simpa [vyperERC20Config] using! hdec0
      by_cases henough : (transferValueWord I).toNat ≤
          (transferFromBalanceWord evmE).toNat
      · by_cases hperm : I.perm = true
        swap
        · -- static mode: both sides halt at the sender debit
          have hpf : I.perm = false := by simpa using hperm
          have hbody := erc20TransferBodyStatic (fork := fork) evmS I
            (by simp only [evmS, evmE, initState]; exact hwv)
            (by simpa [hFromBalance] using henough)
            (by simp only [evmS, evmE, initState]; exact hpf)
          exact (erc20X_transferStatic (g := Sat256.ofUInt256 g)
              hwv hpf hsz68 hsize hcanonTo (by simpa [evmE] using henough) hreach)
            |>.reEquivStaticHalt hcode hd hdec hbody
        by_cases hfit : transferNewToNat evmE I < UInt256.size
        · have henoughS : (transferValueWord I).toNat ≤ (transferFromBalanceWord evmS).toNat := by
            simpa [hFromBalance] using henough
          have hbody := erc20TransferBodyReturns (fork := fork) (hperm := by assumption) evmS I
            (by simp only [evmS, initState]; exact hwv) henoughS
            (by simpa [hNewToNat] using hfit)
          exact (erc20X_transferFromEntry (g := Sat256.ofUInt256 g)
              hwv hperm hsz68 hsize hcanonTo
              (by simpa [evmE] using henough)
              (by simpa [evmE] using hfit) hreach)
            |>.reEquivExecutionGen hcode hd hdec hbody
              (by simp [evmE, evmS, initState, transferPostState, transferAfterDebitState,
                transferSenderSlot, transferSenderSlotI, transferToSlot,
                storageStore_accountMap])
              (returnEquiv_of_encode Reasoning.Theory.boolTrueReturnEncoding)
        · have hover : UInt256.size ≤ transferNewToNat evmE I := by omega
          have henoughS : (transferValueWord I).toNat ≤ (transferFromBalanceWord evmS).toNat := by
            simpa [hFromBalance] using henough
          have hbody := erc20TransferBodyReverts_overflow (fork := fork) (hperm := by assumption) evmS I
            (by simp only [evmS, initState]; exact hwv) henoughS
            (by simpa [hNewToNat] using hover)
          exact (erc20TransferX_overflow (g := Sat256.ofUInt256 g)
              hwv hperm hsz68 hsize hcanonTo
              (by simpa [evmE] using henough)
              (by simpa [evmE] using hover) hreach)
            |>.reEquivExecutionRevert hcode hd hdec hbody
      · have hlt : (transferFromBalanceWord evmE).toNat < (transferValueWord I).toNat := by
          omega
        have hltS : (transferFromBalanceWord evmS).toNat < (transferValueWord I).toNat := by
          simpa [hFromBalance] using hlt
        have hbody := erc20TransferBodyReverts_insufficient (fork := fork) evmS I
          (by simp only [evmS, initState]; exact hwv) hltS
        exact (erc20TransferX_insufficient (g := Sat256.ofUInt256 g)
            hwv hsz68 hsize hcanonTo (by simpa [evmE] using hlt) hreach)
          |>.reEquivExecutionRevert hcode hd hdec hbody
    · have hdec0 := erc20Decode_transfer_none_noncanon (I := I) hsz68 hcanonTo
      have hdec :
          vyperERC20Config.externalABI.decodeCalldata?
            (transferTransition.params.map Param.name)
            (transitionSignature transferTransition).paramTypes I.calldata = none := by
        simpa [vyperERC20Config] using! hdec0
      exact (erc20TransferX_noncanon_to (g := Sat256.ofUInt256 g)
          hwv hsz68 hsize hcanonTo hreach)
        |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 68 := by omega
    have hdec0 := erc20Decode_transfer_none_short (I := I) hsz4 hshort
    have hdec :
        vyperERC20Config.externalABI.decodeCalldata?
          (transferTransition.params.map Param.name)
          (transitionSignature transferTransition).paramTypes I.calldata = none := by
      simpa [vyperERC20Config] using! hdec0
    exact (erc20TransferX_shortarg (g := Sat256.ofUInt256 g) hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hd hdec

theorem erc20TransferRuntimeSuccess
    {σ A I} {g : UInt256}
    (hcode : I.code = vyperERC20Bytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsize : I.calldata.size < UInt256.size)
    (hsel : ((⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    runtimeRefinementFor fork vyperERC20Config erc20Contract
      σ g A I := by
  exact erc20TransferBodyCore hcode hwv hsize hsel
    (erc20X_transferReach (fork := fork) (σ := σ)
      (A := A) (g := Sat256.ofUInt256 g) hcode hsel)

end VyperERC20
