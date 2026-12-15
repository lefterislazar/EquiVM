import Reasoning.ABIComposite
import Examples.OpenZeppelinBench.ERC6909.BalanceOf
import Examples.OpenZeppelinBench.ERC6909.Approve
import Examples.OpenZeppelinBench.ERC6909.Storage
import Examples.OpenZeppelinBench.ERC6909.Routines
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 2000000

namespace OpenZeppelinBench.ERC6909

/-! ## ABI decode and source-level body for `transfer(address,uint256,uint256)` -/

abbrev zeroAccountAddress : AccountAddress :=
  AccountAddress.ofNat 0

/-- The raw ABI word for `transfer`'s `receiver` argument. -/
abbrev transferReceiverWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨0⟩ : UInt256).toNat 32)

/-- The raw ABI word for `transfer`'s `id` argument. -/
abbrev transferIdWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨32⟩ : UInt256).toNat 32)

/-- The raw ABI word for `transfer`'s `amount` argument. -/
abbrev transferAmountWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨64⟩ : UInt256).toNat 32)

abbrev transferReceiverValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (transferReceiverWord I).toNat)

abbrev transferIdValue (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (transferIdWord I).toNat)

abbrev transferAmountValue (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (transferAmountWord I).toNat)

abbrev transferStore (I : ExecutionEnv) : Store :=
  (((∅ : Store).insert "receiver" (transferReceiverValue I)).insert "id"
    (transferIdValue I)).insert "amount" (transferAmountValue I)

abbrev transferSenderWord (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat I.source.val

theorem transferSenderWord_toNat (I : ExecutionEnv) :
    (transferSenderWord I).toNat = I.source.val := by
  unfold transferSenderWord
  exact ulit_toNat' _ (lt_of_lt_of_le I.source.isLt
    (show AccountAddress.size ≤ UInt256.size from by decide))

theorem transferSenderWord_canonical (I : ExecutionEnv) :
    (transferSenderWord I).toNat < EVM.addressModulus := by
  rw [transferSenderWord_toNat]
  change I.source.val < AccountAddress.size
  exact I.source.isLt

theorem transferSender_ofNat (I : ExecutionEnv) :
    AccountAddress.ofNat (transferSenderWord I).toNat = I.source := by
  apply Fin.ext
  unfold AccountAddress.ofNat
  rw [transferSenderWord_toNat, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt I.source.isLt

def transferFromSlot (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  balanceSlot (.address evm.executionEnv.source) (.int (Int.ofNat (transferIdWord I).toNat))

def transferFromSlotI (I : ExecutionEnv) : UInt256 :=
  balanceSlot (.address I.source) (.int (Int.ofNat (transferIdWord I).toNat))

def transferToSlot (I : ExecutionEnv) : UInt256 :=
  balanceSlot (.address (AccountAddress.ofNat (transferReceiverWord I).toNat))
    (.int (Int.ofNat (transferIdWord I).toNat))

def transferFromBalanceWord (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (transferFromSlot evm I)

abbrev transferFromBalanceValue (evm : EVM.State) (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (transferFromBalanceWord evm I).toNat)

abbrev transferStoreFromBalance (evm : EVM.State) (I : ExecutionEnv) : Store :=
  (transferStore I).insert "fromBalance" (transferFromBalanceValue evm I)

def transferDebitWord (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat ((transferFromBalanceWord evm I).toNat - (transferAmountWord I).toNat)

def transferAfterDebitState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner (transferFromSlot evm I)
    (transferDebitWord evm I)

theorem transferAfterDebit_codeOwner (evm : EVM.State) (I : ExecutionEnv) :
    (transferAfterDebitState evm I).executionEnv.codeOwner = evm.executionEnv.codeOwner := by
  simp only [transferAfterDebitState, Stele.EVM.storageStore, State.lookupAccount]
  cases evm.accountMap.get? evm.executionEnv.codeOwner with
  | none => rfl
  | some acc => simp only [Option.option, State.setAccount, Account.updateStorage]

def transferToBalanceWord (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  Stele.EVM.storageLoad (transferAfterDebitState evm I) evm.executionEnv.codeOwner
    (transferToSlot I)

abbrev transferToBalanceValue (evm : EVM.State) (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (transferToBalanceWord evm I).toNat)

abbrev transferStoreToBalance (evm : EVM.State) (I : ExecutionEnv) : Store :=
  (transferStoreFromBalance evm I).insert "toBalance" (transferToBalanceValue evm I)

def transferNewToNat (evm : EVM.State) (I : ExecutionEnv) : ℕ :=
  (transferToBalanceWord evm I).toNat + (transferAmountWord I).toNat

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

/-! ### ABI decoding -/


theorem erc6909Decode_transfer_ok {I : ExecutionEnv}
    (hsz100 : 100 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanonReceiver : (transferReceiverWord I).toNat < EVM.addressModulus) :
    decodeCalldata (transferTransition.params.map Param.name)
      (transitionSignature transferTransition).paramTypes I.calldata =
        some (transferStore I) := by
  show decodeCalldata ["receiver", "id", "amount"] [addr, uint256, uint256] I.calldata = _
  simpa [addr, uint256, abiUInt256, transferStore, transferReceiverValue,
    transferIdValue, transferAmountValue, transferReceiverWord, transferIdWord,
    transferAmountWord, calldataWord]
    using! decodeCalldata_address_uint256_uint256_ok
      (cd := I.calldata) (x := "receiver") (y := "id") (z := "amount")
      hsz100 hbig hcanonReceiver

theorem erc6909Decode_transfer_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 100) :
    decodeCalldata (transferTransition.params.map Param.name)
      (transitionSignature transferTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["receiver", "id", "amount"] [addr, uint256, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256]
    using! decodeCalldata_address_uint256_uint256_none_short
      (cd := I.calldata) (x := "receiver") (y := "id") (z := "amount") hsz4 hshort

theorem erc6909Decode_transfer_none_noncanon_receiver {I : ExecutionEnv}
    (hsz100 : 100 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hnc : ¬ (transferReceiverWord I).toNat < EVM.addressModulus) :
    decodeCalldata (transferTransition.params.map Param.name)
      (transitionSignature transferTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["receiver", "id", "amount"] [addr, uint256, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256, calldataWord, transferReceiverWord]
    using! decodeCalldata_address_uint256_uint256_none_noncanon0
      (cd := I.calldata) (x := "receiver") (y := "id") (z := "amount")
      hsz100 hbig hnc

theorem erc6909Decode_transfer_none_huge {I : ExecutionEnv}
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (transferTransition.params.map Param.name)
      (transitionSignature transferTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["receiver", "id", "amount"] [addr, uint256, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256]
    using! decodeCalldata_address_uint256_uint256_none_huge
      (cd := I.calldata) (x := "receiver") (y := "id") (z := "amount") hbig

theorem erc6909TransferSelector_size {I : ExecutionEnv}
    (hsel : selIs I (erc6909SelBytes 2)) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (erc6909SelBytes 2).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem erc6909Dispatch_transfer {cd : ByteArray}
    (hsel : (erc6909SelBytes 2 == cd.extract 0 4) = true) :
    dispatchMsg contract cd = some transferTransition := by
  have hcd : cd.extract 0 4 = erc6909SelBytes 2 :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [allowanceTransition, approveTransition, balanceOfTransition, isOperatorTransition,
      setOperatorTransition, supportsInterfaceTransition])
    (post := [transferFromTransition])
    rfl rfl ?_ (by
      rw [selectorOf, erc6909TransferSelectorBytes]
      simpa [erc6909SelBytes] using hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [selectorOf, erc6909AllowanceSelectorBytes, hcd]; decide
  · rw [selectorOf, erc6909ApproveSelectorBytes, hcd]; decide
  · rw [selectorOf, erc6909BalanceOfSelectorBytes, hcd]; decide
  · rw [selectorOf, erc6909IsOperatorSelectorBytes, hcd]; decide
  · rw [selectorOf, erc6909SetOperatorSelectorBytes, hcd]; decide
  · rw [selectorOf, erc6909SupportsInterfaceSelectorBytes, hcd]; decide

/-! ### Source expression and storage facts -/

theorem transferStore_receiver (I : ExecutionEnv) :
    (transferStore I).get? "receiver" = some (transferReceiverValue I) := by
  rw [transferStore, store_get_ne _ _ (by decide), store_get_ne _ _ (by decide),
    store_get_self]

theorem transferStore_id (I : ExecutionEnv) :
    (transferStore I).get? "id" = some (transferIdValue I) := by
  rw [transferStore, store_get_ne _ _ (by decide), store_get_self]

theorem transferStore_amount (I : ExecutionEnv) :
    (transferStore I).get? "amount" = some (transferAmountValue I) := by
  rw [transferStore, store_get_self]

theorem transferStore_balances (I : ExecutionEnv) :
    (transferStore I).get? "_balances" = none := by
  rw [transferStore, store_get_ne _ _ (by decide), store_get_ne _ _ (by decide),
    store_get_ne _ _ (by decide)]
  simp

theorem transferStoreFromBalance_fromBalance (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreFromBalance evm I).get? "fromBalance" =
      some (transferFromBalanceValue evm I) := by
  rw [transferStoreFromBalance, store_get_self]

theorem transferStoreFromBalance_receiver (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreFromBalance evm I).get? "receiver" = some (transferReceiverValue I) := by
  rw [transferStoreFromBalance, store_get_ne _ _ (by decide), transferStore_receiver]

theorem transferStoreFromBalance_id (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreFromBalance evm I).get? "id" = some (transferIdValue I) := by
  rw [transferStoreFromBalance, store_get_ne _ _ (by decide), transferStore_id]

theorem transferStoreFromBalance_amount (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreFromBalance evm I).get? "amount" = some (transferAmountValue I) := by
  rw [transferStoreFromBalance, store_get_ne _ _ (by decide), transferStore_amount]

theorem transferStoreFromBalance_balances (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreFromBalance evm I).get? "_balances" = none := by
  rw [transferStoreFromBalance, store_get_ne _ _ (by decide), transferStore_balances]

theorem transferStoreToBalance_toBalance (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreToBalance evm I).get? "toBalance" =
      some (transferToBalanceValue evm I) := by
  rw [transferStoreToBalance, store_get_self]

theorem transferStoreToBalance_amount (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreToBalance evm I).get? "amount" = some (transferAmountValue I) := by
  rw [transferStoreToBalance, store_get_ne _ _ (by decide), transferStoreFromBalance_amount]

theorem transferStoreNewToBalance_newToBalance (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreNewToBalance evm I).get? "newToBalance" =
      some (transferNewToValue evm I) := by
  rw [transferStoreNewToBalance, store_get_self]

theorem transferStoreNewToBalance_receiver (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreNewToBalance evm I).get? "receiver" = some (transferReceiverValue I) := by
  rw [transferStoreNewToBalance, store_get_ne _ _ (by decide), transferStoreToBalance,
    store_get_ne _ _ (by decide), transferStoreFromBalance_receiver]

theorem transferStoreNewToBalance_balances (evm : EVM.State) (I : ExecutionEnv) :
    (transferStoreNewToBalance evm I).get? "_balances" = none := by
  rw [transferStoreNewToBalance, store_get_ne _ _ (by decide), transferStoreToBalance,
    store_get_ne _ _ (by decide), transferStoreFromBalance_balances]

theorem evalExpr_transfer_sender (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := transferStore I } evm
      sender = .ok (.address evm.executionEnv.source) := by
  simp [sender, evalExpr?, envValue, pure]

theorem evalExpr_transfer_receiver (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := transferStore I } evm
      (.var "receiver") = .ok (transferReceiverValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStore_receiver]

theorem evalExpr_transfer_id (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := transferStore I } evm
      (.var "id") = .ok (transferIdValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStore_id]

theorem evalExpr_transfer_amount_fromBalance (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? config
      { contract := contract, locals := transferStoreFromBalance evm I } evm'
      (.var "amount") = .ok (transferAmountValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStoreFromBalance_amount]

theorem evalExpr_transfer_receiver_fromBalance (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? config
      { contract := contract, locals := transferStoreFromBalance evm I } evm'
      (.var "receiver") = .ok (transferReceiverValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStoreFromBalance_receiver]

theorem evalExpr_transfer_id_fromBalance (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? config
      { contract := contract, locals := transferStoreFromBalance evm I } evm'
      (.var "id") = .ok (transferIdValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStoreFromBalance_id]

theorem evalExpr_transfer_receiver_toBalance (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? config
      { contract := contract, locals := transferStoreToBalance evm I } evm'
      (.var "receiver") = .ok (transferReceiverValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStoreToBalance, store_get_ne _ _ (by decide), transferStoreFromBalance_receiver]

theorem evalExpr_transfer_id_toBalance (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? config
      { contract := contract, locals := transferStoreToBalance evm I } evm'
      (.var "id") = .ok (transferIdValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStoreToBalance, store_get_ne _ _ (by decide), transferStoreFromBalance_id]

theorem evalExpr_transfer_receiver_newToBalance (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? config
      { contract := contract, locals := transferStoreNewToBalance evm I } evm'
      (.var "receiver") = .ok (transferReceiverValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStoreNewToBalance_receiver]

theorem evalExpr_transfer_id_newToBalance (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? config
      { contract := contract, locals := transferStoreNewToBalance evm I } evm'
      (.var "id") = .ok (transferIdValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStoreNewToBalance, store_get_ne _ _ (by decide), transferStoreToBalance,
    store_get_ne _ _ (by decide), transferStoreFromBalance_id]

theorem evalExpr_transfer_sender_nonzero_true (evm : EVM.State) (I : ExecutionEnv)
    (hnz : evm.executionEnv.source ≠ zeroAccountAddress) :
    evalExpr? config { contract := contract, locals := transferStore I } evm
      (.binary .ne sender zeroAddr) = .ok (.bool true) := by
  simp only [sender, zeroAddr, addrSt, evalExpr?, castValue?, EvalResult.ofOption,
    EvalResult.bind, bind, pure, envValue]
  have hne : ((.address evm.executionEnv.source : Value) ==
      .address zeroAccountAddress) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    simp only [Value.address.injEq] at h
    exact hnz h
  simp [evalBinaryOp?, hne]

theorem evalExpr_transfer_sender_nonzero_false (evm : EVM.State) (I : ExecutionEnv)
    (hz : evm.executionEnv.source = zeroAccountAddress) :
    evalExpr? config { contract := contract, locals := transferStore I } evm
      (.binary .ne sender zeroAddr) = .ok (.bool false) := by
  simp only [sender, zeroAddr, addrSt, evalExpr?, castValue?, EvalResult.ofOption,
    EvalResult.bind, bind, pure, envValue]
  rw [hz]
  simp [zeroAccountAddress, evalBinaryOp?]

theorem evalExpr_transfer_receiver_nonzero_true (evm : EVM.State) (I : ExecutionEnv)
    (hnz : AccountAddress.ofNat (transferReceiverWord I).toNat ≠ zeroAccountAddress) :
    evalExpr? config { contract := contract, locals := transferStore I } evm
      (.binary .ne (.var "receiver") zeroAddr) = .ok (.bool true) := by
  simp only [zeroAddr, addrSt, evalExpr?, castValue?, EvalResult.ofOption,
    EvalResult.bind, bind, pure]
  rw [transferStore_receiver]
  have hne :
      ((transferReceiverValue I : Value) == .address zeroAccountAddress) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    simp only [transferReceiverValue, Value.address.injEq] at h
    exact hnz h
  simp [evalBinaryOp?, transferReceiverValue, hne]

theorem evalExpr_transfer_receiver_nonzero_false (evm : EVM.State) (I : ExecutionEnv)
    (hz : AccountAddress.ofNat (transferReceiverWord I).toNat = zeroAccountAddress) :
    evalExpr? config { contract := contract, locals := transferStore I } evm
      (.binary .ne (.var "receiver") zeroAddr) = .ok (.bool false) := by
  simp only [zeroAddr, addrSt, evalExpr?, castValue?, EvalResult.ofOption,
    EvalResult.bind, bind, pure]
  rw [transferStore_receiver]
  simp [evalBinaryOp?, transferReceiverValue, zeroAccountAddress, hz]

def transferFromEvaledRef (evm : EVM.State) (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "_balances",
    steps := [.mindex (.address evm.executionEnv.source),
      .mindex (.int (Int.ofNat (transferIdWord I).toNat))] }

theorem evalStorageRef_transfer_from_balance (evm : EVM.State) (I : ExecutionEnv) :
    evalStorageRef config { contract := contract, locals := transferStore I } evm
      (balanceRef sender (.var "id")) = .ok (transferFromEvaledRef evm I) := by
  simp [evalStorageRef, evalStorageRefStep, balanceRef, sender, envValue,
    evalExpr_transfer_id, transferFromEvaledRef, transferIdValue, valueToKey?,
    EvalResult.seqList,
    EvalResult.bind, EvalResult.ofOption, bind, pure, evalExpr?]

theorem evalExpr_transfer_from_balance (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := transferStore I } evm
      (.storage (balanceRef sender (.var "id"))) =
        .ok (transferFromBalanceValue evm I) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int)
    (loc := wordLoc (transferFromSlot evm I))
    (hbase := by simpa [balanceRef] using transferStore_balances I)
    (her := evalStorageRef_transfer_from_balance evm I)
    (hty := by
      simp [storageTypeAt?, transferFromEvaledRef, contract, storageDecls, uint256St,
        storageTypeStep?])
    (hloc := by rfl)]
  simp [show wordLoc = uint256Loc from rfl, transferFromEvaledRef, transferFromSlot,
    transferFromBalanceWord,
    storageLocLoad_uint256]

theorem evalExpr_transfer_require_from_true (evm : EVM.State) (I : ExecutionEnv)
    (henough : (transferAmountWord I).toNat ≤ (transferFromBalanceWord evm I).toNat) :
    evalExpr? config
      { contract := contract, locals := transferStoreFromBalance evm I } evm
      (.binary .ge (.var "fromBalance") (.var "amount")) = .ok (.bool true) := by
  simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [transferStoreFromBalance_fromBalance, transferStoreFromBalance_amount]
  simp [evalBinaryOp?, transferFromBalanceValue, transferAmountValue]
  exact henough

theorem evalExpr_transfer_require_from_false (evm : EVM.State) (I : ExecutionEnv)
    (hlt : (transferFromBalanceWord evm I).toNat < (transferAmountWord I).toNat) :
    evalExpr? config
      { contract := contract, locals := transferStoreFromBalance evm I } evm
      (.binary .ge (.var "fromBalance") (.var "amount")) = .ok (.bool false) := by
  simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [transferStoreFromBalance_fromBalance, transferStoreFromBalance_amount]
  simp [evalBinaryOp?, transferFromBalanceValue, transferAmountValue]
  omega

theorem evalExpr_transfer_debit (evm : EVM.State) (I : ExecutionEnv)
    (henough : (transferAmountWord I).toNat ≤ (transferFromBalanceWord evm I).toNat) :
    evalExpr? config
      { contract := contract, locals := transferStoreFromBalance evm I } evm
      (.binary .sub (.var "fromBalance") (.var "amount")) =
        .ok (.int (Int.ofNat (transferDebitWord evm I).toNat)) := by
  have hsub :
      Int.ofNat (transferFromBalanceWord evm I).toNat -
          Int.ofNat (transferAmountWord I).toNat =
        Int.ofNat ((transferFromBalanceWord evm I).toNat - (transferAmountWord I).toNat) := by
    exact (Int.ofNat_sub henough).symm
  have htoNat : (transferDebitWord evm I).toNat =
      (transferFromBalanceWord evm I).toNat - (transferAmountWord I).toNat := by
    unfold transferDebitWord
    exact ulit_toNat' _ (lt_of_le_of_lt (Nat.sub_le _ _) (transferFromBalanceWord evm I).val.isLt)
  simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [transferStoreFromBalance_fromBalance, transferStoreFromBalance_amount]
  simp [evalBinaryOp?, transferFromBalanceValue, transferAmountValue, hsub, htoNat]
  exact hsub

theorem evalStorageRef_transfer_from_balance_fromBalance
    (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalStorageRef config
      { contract := contract, locals := transferStoreFromBalance evm I } evm'
      (balanceRef sender (.var "id")) = .ok (transferFromEvaledRef evm' I) := by
  simp [evalStorageRef, evalStorageRefStep, balanceRef, sender, envValue,
    evalExpr_transfer_id_fromBalance, transferFromEvaledRef, transferIdValue,
    valueToKey?, EvalResult.seqList,
    EvalResult.bind, EvalResult.ofOption, bind, pure, evalExpr?]

theorem transferAssignFrom (evm : EVM.State) (I : ExecutionEnv) :
    assignStorageRef? config
      { contract := contract, locals := transferStoreFromBalance evm I } evm
      .storage (balanceRef sender (.var "id"))
      (.int (Int.ofNat (transferDebitWord evm I).toNat)) =
        .ok ({ contract := contract, locals := transferStoreFromBalance evm I },
          transferAfterDebitState evm I) := by
  simp only [balanceRef]
  apply assignStorageRef_storage_scalar (hbackend := rfl) (hleaf := Or.inl ⟨_, rfl⟩) (ty := uint256St)
      (loc := wordLoc (transferFromSlot evm I))
      (hbase := by simpa [balanceRef] using transferStoreFromBalance_balances evm I)
      (her := by
        simpa [balanceRef] using evalStorageRef_transfer_from_balance_fromBalance evm evm I)
      (hty := by
        simp [storageTypeAt?, transferFromEvaledRef, contract, storageDecls, uint256St,
          storageTypeStep?])
      (hloc := by rfl)
  erw [storageLocStore_uint256]
  simp [transferAfterDebitState, transferFromSlot]

def transferToEvaledRef (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "_balances",
    steps := [.mindex (.address (AccountAddress.ofNat (transferReceiverWord I).toNat)),
      .mindex (.int (Int.ofNat (transferIdWord I).toNat))] }

theorem evalStorageRef_transfer_to_balance_fromBalance
    (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalStorageRef config
      { contract := contract, locals := transferStoreFromBalance evm I } evm'
      (balanceRef (.var "receiver") (.var "id")) = .ok (transferToEvaledRef I) := by
  simp [evalStorageRef, evalStorageRefStep, balanceRef, transferToEvaledRef,
    evalExpr_transfer_receiver_fromBalance, evalExpr_transfer_id_fromBalance,
    transferReceiverValue, transferIdValue, valueToKey?, EvalResult.seqList,
    EvalResult.bind, EvalResult.ofOption, bind, pure, evalExpr?]

theorem evalStorageRef_transfer_to_balance_toBalance
    (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalStorageRef config
      { contract := contract, locals := transferStoreToBalance evm I } evm'
      (balanceRef (.var "receiver") (.var "id")) = .ok (transferToEvaledRef I) := by
  simp [evalStorageRef, evalStorageRefStep, balanceRef, transferToEvaledRef,
    evalExpr_transfer_receiver_toBalance, evalExpr_transfer_id_toBalance,
    transferReceiverValue, transferIdValue, valueToKey?, EvalResult.seqList,
    EvalResult.bind, EvalResult.ofOption, bind, pure, evalExpr?]

theorem evalStorageRef_transfer_to_balance_newToBalance
    (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalStorageRef config
      { contract := contract, locals := transferStoreNewToBalance evm I } evm'
      (balanceRef (.var "receiver") (.var "id")) = .ok (transferToEvaledRef I) := by
  simp [evalStorageRef, evalStorageRefStep, balanceRef, transferToEvaledRef,
    transferReceiverValue, transferIdValue, valueToKey?, EvalResult.seqList,
    EvalResult.bind, EvalResult.ofOption, bind, pure, evalExpr_transfer_receiver_newToBalance,
    evalExpr_transfer_id_newToBalance]

theorem evalExpr_transfer_to_balance (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config
      { contract := contract, locals := transferStoreFromBalance evm I }
      (transferAfterDebitState evm I) (.storage (balanceRef (.var "receiver") (.var "id"))) =
        .ok (transferToBalanceValue evm I) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int)
    (loc := wordLoc (transferToSlot I))
    (hbase := by simpa [balanceRef] using transferStoreFromBalance_balances evm I)
    (her := evalStorageRef_transfer_to_balance_fromBalance evm (transferAfterDebitState evm I) I)
    (hty := by
      simp [storageTypeAt?, transferToEvaledRef, contract, storageDecls, uint256St,
        storageTypeStep?])
    (hloc := by rfl)]
  simp [show wordLoc = uint256Loc from rfl, transferToEvaledRef, transferToSlot,
    transferToBalanceWord,
    storageLocLoad_uint256, transferAfterDebit_codeOwner]

theorem evalExpr_transfer_newToBalance (evm : EVM.State) (I : ExecutionEnv)
    (hfit : transferNewToNat evm I < UInt256.size) :
    evalExpr? config
      { contract := contract, locals := transferStoreToBalance evm I }
      (transferAfterDebitState evm I)
      (valueInUInt256 (.binary .add (.var "toBalance") (.var "amount"))) =
        .ok (transferNewToValue evm I) := by
  have hlt : ¬ Int.ofNat (transferNewToNat evm I) ≥ (2 : Int) ^ 256 := by
    exact not_le.mpr (Int.ofNat_lt.mpr (by simpa [UInt256.size] using hfit))
  simp only [valueInUInt256, evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [transferStoreToBalance_toBalance, transferStoreToBalance_amount]
  simp [evalBinaryOp?, transferToBalanceValue, transferAmountValue, transferNewToValue,
    transferNewToNat, uint256Int, hlt]
  constructor
  · omega
  · have hfitNat :
        (transferToBalanceWord evm I).toNat + (transferAmountWord I).toNat < 2 ^ 256 := by
      simpa [transferNewToNat, UInt256.size] using hfit
    omega

theorem evalExpr_transfer_newToBalance_revert (evm : EVM.State) (I : ExecutionEnv)
    (hover : UInt256.size ≤ transferNewToNat evm I) :
    evalExpr? config
      { contract := contract, locals := transferStoreToBalance evm I }
      (transferAfterDebitState evm I)
      (valueInUInt256 (.binary .add (.var "toBalance") (.var "amount"))) = .revert := by
  have hge : Int.ofNat (transferNewToNat evm I) ≥ (2 : Int) ^ 256 := by
    rw [UInt256.size] at hover
    exact Int.ofNat_le.mpr hover
  simp only [valueInUInt256, evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [transferStoreToBalance_toBalance, transferStoreToBalance_amount]
  simp [evalBinaryOp?, transferToBalanceValue, transferAmountValue, transferNewToValue,
    transferNewToNat, uint256Int]
  intro _
  simpa [transferNewToNat] using hge

theorem evalExpr_transfer_newToBalance_var (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config
      { contract := contract, locals := transferStoreNewToBalance evm I }
      (transferAfterDebitState evm I) (.var "newToBalance") =
        .ok (transferNewToValue evm I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStoreNewToBalance_newToBalance]

theorem transferAssignTo (evm : EVM.State) (I : ExecutionEnv)
    (hfit : transferNewToNat evm I < UInt256.size) :
    assignStorageRef? config
      { contract := contract, locals := transferStoreToBalance evm I }
      (transferAfterDebitState evm I) .storage (balanceRef (.var "receiver") (.var "id"))
      (transferNewToValue evm I) =
        .ok ({ contract := contract, locals := transferStoreToBalance evm I },
          transferPostState evm I) := by
  simp only [balanceRef]
  apply assignStorageRef_storage_scalar (hbackend := rfl) (hleaf := Or.inl ⟨_, rfl⟩) (ty := uint256St)
      (loc := wordLoc (transferToSlot I))
      (hbase := by
        simp [balanceRef, transferStoreToBalance, transferStoreFromBalance, transferStore])
      (her := evalStorageRef_transfer_to_balance_toBalance evm
        (transferAfterDebitState evm I) I)
      (hty := by
        simp [storageTypeAt?, transferToEvaledRef, contract, storageDecls, uint256St,
          storageTypeStep?])
      (hloc := by simp [config, transferToEvaledRef, transferToSlot])
  rw [← transferNewToWord_toNat evm I hfit]
  erw [storageLocStore_uint256]
  simp [transferPostState, transferToSlot, transferAfterDebit_codeOwner]

theorem erc6909TransferBodyReturns (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsender : evm.executionEnv.source ≠ zeroAccountAddress)
    (hreceiver : AccountAddress.ofNat (transferReceiverWord I).toNat ≠ zeroAccountAddress)
    (henough : (transferAmountWord I).toNat ≤ (transferFromBalanceWord evm I).toNat)
    (hfit : transferNewToNat evm I < UInt256.size)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork config contract evm (transferStore I)
      transferTransition.body
      (.returned { contract := contract, locals := transferStoreToBalance evm I }
        (transferPostState evm I) (some [(.bool true)])) := by
  refine ExecFuncBody.execBlockRet ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transfer_sender_nonzero_true evm I hsender)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transfer_receiver_nonzero_true evm I hreceiver)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transfer_from_balance evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transfer_require_from_true evm I henough)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa [transferAfterDebitState] using hperm))
      (evalExpr_transfer_debit evm I henough) (transferAssignFrom evm I)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transfer_to_balance evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa [transferAfterDebitState] using hperm))
      (evalExpr_transfer_newToBalance evm I hfit)
      (transferAssignTo evm I hfit)) ?_
  exact ExecBlock.consReturn (ExecStmt.return (by simp [evalExprs?, evalExpr?, EvalResult.bind, bind, pure]))

/-- Static mode: the body halts at the sender debit. -/
theorem erc6909TransferBodyStatic (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsender : evm.executionEnv.source ≠ zeroAccountAddress)
    (hreceiver : AccountAddress.ofNat (transferReceiverWord I).toNat ≠ zeroAccountAddress)
    (henough : (transferAmountWord I).toNat ≤ (transferFromBalanceWord evm I).toNat)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork config contract evm (transferStore I)
      transferTransition.body .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transfer_sender_nonzero_true evm I hsender)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transfer_receiver_nonzero_true evm I hreceiver)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transfer_from_balance evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transfer_require_from_true evm I henough)) ?_
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (evalExpr_transfer_debit evm I henough) (transferAssignFrom evm I)
      hperm)

theorem erc6909TransferBodySourceCore (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsender : evm.executionEnv.source ≠ zeroAccountAddress)
    (hreceiver : AccountAddress.ofNat (transferReceiverWord I).toNat ≠ zeroAccountAddress)
    (henough : (transferAmountWord I).toNat ≤ (transferFromBalanceWord evm I).toNat)
    (hfit : transferNewToNat evm I < UInt256.size)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork config contract evm (transferStore I)
      transferTransition.body
      (.returned { contract := contract, locals := transferStoreToBalance evm I }
        (transferPostState evm I) (some [(.bool true)])) :=
  erc6909TransferBodyReturns (hperm := by assumption) evm I hwv hsender hreceiver henough hfit

theorem erc6909TransferBodyReverts_sender_zero (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hz : evm.executionEnv.source = zeroAccountAddress) :
    ExecTransitionBody fork config contract evm (transferStore I)
      transferTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (evalExpr_transfer_sender_nonzero_false evm I hz))

theorem erc6909TransferBodyReverts_receiver_zero (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsender : evm.executionEnv.source ≠ zeroAccountAddress)
    (hz : AccountAddress.ofNat (transferReceiverWord I).toNat = zeroAccountAddress) :
    ExecTransitionBody fork config contract evm (transferStore I)
      transferTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transfer_sender_nonzero_true evm I hsender)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (evalExpr_transfer_receiver_nonzero_false evm I hz))

theorem erc6909TransferBodyReverts_insufficient (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsender : evm.executionEnv.source ≠ zeroAccountAddress)
    (hreceiver : AccountAddress.ofNat (transferReceiverWord I).toNat ≠ zeroAccountAddress)
    (hlt : (transferFromBalanceWord evm I).toNat < (transferAmountWord I).toNat) :
    ExecTransitionBody fork config contract evm (transferStore I)
      transferTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transfer_sender_nonzero_true evm I hsender)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transfer_receiver_nonzero_true evm I hreceiver)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transfer_from_balance evm I)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (evalExpr_transfer_require_from_false evm I hlt))

theorem erc6909TransferBodyReverts_overflow (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsender : evm.executionEnv.source ≠ zeroAccountAddress)
    (hreceiver : AccountAddress.ofNat (transferReceiverWord I).toNat ≠ zeroAccountAddress)
    (henough : (transferAmountWord I).toNat ≤ (transferFromBalanceWord evm I).toNat)
    (hover : UInt256.size ≤ transferNewToNat evm I)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork config contract evm (transferStore I)
      transferTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transfer_sender_nonzero_true evm I hsender)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transfer_receiver_nonzero_true evm I hreceiver)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transfer_from_balance evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transfer_require_from_true evm I henough)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa [transferAfterDebitState] using hperm))
      (evalExpr_transfer_debit evm I henough) (transferAssignFrom evm I)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transfer_to_balance evm I)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.assignExprRevert (evalExpr_transfer_newToBalance_revert evm I hover))

/-! ## EVM traces over the block summaries

`transfer` enters `_transfer(msg.sender, receiver, id, amount)` at pc 661 with return address
512 (blocks 209, 1742, 223, 499); the `_transfer`/`_update` routines are in `Routines.lean`. -/

theorem transferSenderWord_ne_zero {I : ExecutionEnv} (hsource : I.source ≠ AccountAddress.ofNat 0) :
    transferSenderWord I ≠ ⟨0⟩ := fun hzero =>
  hsource ((transferSender_ofNat I).symm.trans (by rw [hzero]; rfl))

theorem transferSenderWord_eq_zero {I : ExecutionEnv} (hsource : I.source = AccountAddress.ofNat 0) :
    transferSenderWord I = ⟨0⟩ := by
  unfold transferSenderWord
  rw [hsource]
  decide

/-- The sender's balance slot as nested `mapSlot`s of the words on the stack. -/
theorem transferFromSlotI_eq (I : ExecutionEnv) :
    transferFromSlotI I = erc6909BalanceSlot (transferSenderWord I) (transferIdWord I) := by
  have hownerKey : keyValueToWord (.address I.source) = transferSenderWord I := by
    rw [← transferSender_ofNat I]
    exact keyValueToWord_address_of_canonical _ (transferSenderWord_canonical I)
  rw [transferFromSlotI, balanceSlot, hownerKey, keyValueToWord_uint256]

/-- The receiver's balance slot as nested `mapSlot`s of the words on the stack. -/
theorem transferToSlot_eq (I : ExecutionEnv)
    (hcanonReceiver : (transferReceiverWord I).toNat < EVM.addressModulus) :
    transferToSlot I = erc6909BalanceSlot (transferReceiverWord I) (transferIdWord I) := by
  rw [transferToSlot, balanceSlot, keyValueToWord_address_of_canonical _ hcanonReceiver,
    keyValueToWord_uint256]

theorem transferFromBalanceWord_eq (σ : AccountMap) (g : Sat256) (A : Substate)
    (I : ExecutionEnv) :
    transferFromBalanceWord (initState σ g A I) I =
      erc6909Store σ I.codeOwner (transferFromSlotI I) := by
  simp [transferFromBalanceWord, transferFromSlot, transferFromSlotI, initState,
    Stele.EVM.storageLoad, State.lookupAccount, Account.lookupStorage, erc6909Store]

theorem transferToBalanceWord_eq (σ : AccountMap) (g : Sat256) (A : Substate)
    (I : ExecutionEnv) :
    transferToBalanceWord (initState σ g A I) I =
      erc6909Store (sstoreAccountMap I.codeOwner σ (transferFromSlotI I)
        (transferDebitWord (initState σ g A I) I)) I.codeOwner (transferToSlot I) := by
  simp [transferToBalanceWord, transferAfterDebitState, transferFromSlot, transferFromSlotI,
    initState, Stele.EVM.storageLoad, State.lookupAccount, Account.lookupStorage,
    storageStore_accountMap, erc6909Store]

/-- `_update`'s debited accounts are the source-level ones. -/
theorem transferDebitAcc_eq {σ : AccountMap} {g : Sat256} {A : Substate} {I : ExecutionEnv}
    (henough : (transferAmountWord I).toNat ≤
      (transferFromBalanceWord (initState σ g A I) I).toNat) :
    erc6909DebitAcc I.codeOwner σ (transferSenderWord I) (transferIdWord I)
        (transferAmountWord I) =
      sstoreAccountMap I.codeOwner σ (transferFromSlotI I)
        (transferDebitWord (initState σ g A I) I) := by
  have hdebit : UInt256.sub (transferFromBalanceWord (initState σ g A I) I)
      (transferAmountWord I) = transferDebitWord (initState σ g A I) I := by
    apply u256_inj
    rw [usub_toNat henough]
    unfold transferDebitWord
    rw [ulit_toNat' _ (lt_of_le_of_lt
      (Nat.sub_le (transferFromBalanceWord (initState σ g A I) I).toNat
        (transferAmountWord I).toNat)
      (transferFromBalanceWord (initState σ g A I) I).val.isLt)]
  rw [erc6909DebitAcc, ← transferFromSlotI_eq, ← transferFromBalanceWord_eq σ g A I, hdebit]

/-- `_update`'s debited and credited accounts are the source-level ones. -/
theorem transferAcc_eq {σ : AccountMap} {g : Sat256} {A : Substate} {I : ExecutionEnv}
    (hcanonReceiver : (transferReceiverWord I).toNat < EVM.addressModulus)
    (henough : (transferAmountWord I).toNat ≤
      (transferFromBalanceWord (initState σ g A I) I).toNat)
    (hfit : transferNewToNat (initState σ g A I) I < UInt256.size) :
    erc6909CreditAcc I.codeOwner
        (erc6909DebitAcc I.codeOwner σ (transferSenderWord I) (transferIdWord I)
          (transferAmountWord I))
        (transferReceiverWord I) (transferIdWord I) (transferAmountWord I) =
      sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner σ (transferFromSlotI I)
          (transferDebitWord (initState σ g A I) I))
        (transferToSlot I) (transferNewToWord (initState σ g A I) I) := by
  have hnew : transferToBalanceWord (initState σ g A I) I + transferAmountWord I =
      transferNewToWord (initState σ g A I) I := by
    apply u256_inj
    rw [uadd_toNat, Nat.mod_eq_of_lt (by simpa [transferNewToNat] using hfit)]
    unfold transferNewToWord
    rw [ulit_toNat' _ hfit]
    rfl
  rw [erc6909CreditAcc, transferDebitAcc_eq henough, ← transferToSlot_eq I hcanonReceiver,
    ← transferToBalanceWord_eq σ g A I, hnew]

/-- The sender has `amount`, in the routines' vocabulary. -/
theorem transferEnough_eq {σ : AccountMap} {g : Sat256} {A : Substate} {I : ExecutionEnv} :
    (transferFromBalanceWord (initState σ g A I) I) =
      erc6909Store σ I.codeOwner (erc6909BalanceSlot (transferSenderWord I) (transferIdWord I))
    := by
  rw [transferFromBalanceWord_eq σ g A I, transferFromSlotI_eq]

/-- The receiver's credited balance, in the routines' vocabulary. -/
theorem transferNewToNat_eq {σ : AccountMap} {g : Sat256} {A : Substate} {I : ExecutionEnv}
    (hcanonReceiver : (transferReceiverWord I).toNat < EVM.addressModulus)
    (henough : (transferAmountWord I).toNat ≤
      (transferFromBalanceWord (initState σ g A I) I).toNat) :
    transferNewToNat (initState σ g A I) I =
      (erc6909Store (erc6909DebitAcc I.codeOwner σ (transferSenderWord I) (transferIdWord I)
          (transferAmountWord I)) I.codeOwner
        (erc6909BalanceSlot (transferReceiverWord I) (transferIdWord I))).toNat +
        (transferAmountWord I).toNat := by
  rw [transferNewToNat, transferDebitAcc_eq henough, ← transferToSlot_eq I hcanonReceiver,
    ← transferToBalanceWord_eq σ g A I]

open erc6909BenchBlocks in
/-- The dispatch arm and decoder (blocks 209, 1742, 223, 499) enter
    `_transfer(caller, receiver, id, amount)` at pc 661. -/
theorem erc6909TransferX_toTransfer {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonReceiver : (transferReceiverWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) ⟨209⟩
      [sel] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) (UInt256.ofNat 661)
      [transferAmountWord I, transferIdWord I, transferReceiverWord I, transferSenderWord I,
        UInt256.ofNat 512, ⟨0⟩, transferAmountWord I, transferIdWord I, transferReceiverWord I,
        UInt256.ofNat 193, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, r209⟩ := hreach
  obtain ⟨_, _, r223⟩ := erc6909Decode1742 (erc6909Bench_block_209 (by rd_stack) r209)
    (solcCalldataStaticLenCheckOk (words := 3) (by simpa using hsz100) hszhi hsize)
    hcanonReceiver (by jump_dest) (by rd_stack)
  exact ⟨_, _, erc6909Bench_block_499 (by rd_stack) (erc6909Bench_block_223 (by rd_stack) r223)⟩

open erc6909BenchBlocks in
theorem erc6909TransferX_shortarg {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 100)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) ⟨209⟩
      [sel] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r209⟩ := hreach
  exact erc6909Decode1742Len (erc6909Bench_block_209 (by rd_stack) r209)
    (solcCalldataStaticLenCheckShort (words := 3) hsz4 (by simpa using hshort) hsize
      (by norm_num)) (by rd_stack)

open erc6909BenchBlocks in
theorem erc6909TransferX_hugearg {σ A I} {g : Sat256} {sel : UInt256}
    (hsize : I.calldata.size < UInt256.size) (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) ⟨209⟩
      [sel] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r209⟩ := hreach
  exact erc6909Decode1742Len (erc6909Bench_block_209 (by rd_stack) r209)
    (solcCalldataStaticLenCheckHuge (words := 3) hbig hsize (by norm_num)) (by rd_stack)

open erc6909BenchBlocks in
theorem erc6909TransferX_noncanon_receiver {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hnc : UInt256.eq (transferReceiverWord I)
      (UInt256.land (transferReceiverWord I) solcAddrMask) = ⟨0⟩)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) ⟨209⟩
      [sel] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r209⟩ := hreach
  exact erc6909Decode1742Noncanon (erc6909Bench_block_209 (by rd_stack) r209)
    (solcCalldataStaticLenCheckOk (words := 3) (by simpa using hsz100) hszhi hsize) hnc
    (by rd_stack)

/-- `_transfer` reverts with `ERC6909InvalidSender(0)`. -/
theorem erc6909TransferX_revert_sender_zero {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonReceiver : (transferReceiverWord I).toNat < EVM.addressModulus)
    (hsource : I.source = AccountAddress.ofNat 0)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) ⟨209⟩
      [sel] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r661⟩ := erc6909TransferX_toTransfer hsz100 hsize hszhi hcanonReceiver hreach
  exact erc6909Transfer661SenderZero r661 (transferSenderWord_eq_zero hsource) (by rd_stack)

/-- `_transfer` reverts with `ERC6909InvalidReceiver(0)`. -/
theorem erc6909TransferX_revert_receiver_zero {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonReceiver : (transferReceiverWord I).toNat < EVM.addressModulus)
    (hsource : I.source ≠ AccountAddress.ofNat 0)
    (hreceiver : AccountAddress.ofNat (transferReceiverWord I).toNat = AccountAddress.ofNat 0)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) ⟨209⟩
      [sel] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r661⟩ := erc6909TransferX_toTransfer hsz100 hsize hszhi hcanonReceiver hreach
  exact erc6909Transfer661ReceiverZero r661 (transferSenderWord_canonical I)
    (transferSenderWord_ne_zero hsource)
    ((accountAddress_ofNat_zero_iff hcanonReceiver).mp hreceiver) (by rd_stack)

/-- `_update` reverts with `ERC6909InsufficientBalance`. -/
theorem erc6909TransferX_insufficient {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonReceiver : (transferReceiverWord I).toNat < EVM.addressModulus)
    (hsource : I.source ≠ AccountAddress.ofNat 0)
    (hreceiver : AccountAddress.ofNat (transferReceiverWord I).toNat ≠ AccountAddress.ofNat 0)
    (hlt : (transferFromBalanceWord (initState σ g A I) I).toNat <
      (transferAmountWord I).toNat)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) ⟨209⟩
      [sel] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r661⟩ := erc6909TransferX_toTransfer hsz100 hsize hszhi hcanonReceiver hreach
  rw [transferEnough_eq] at hlt
  exact erc6909Transfer661Insufficient r661 (transferSenderWord_canonical I)
    (transferSenderWord_ne_zero hsource) hcanonReceiver
    (fun h0 => hreceiver ((accountAddress_ofNat_zero_iff hcanonReceiver).mpr h0)) hlt
    (by rd_stack)

/-- `_update` halts at the debit's `SSTORE` in static mode. -/
theorem erc6909TransferX_static {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4) (hpf : I.perm = false)
    (hcanonReceiver : (transferReceiverWord I).toNat < EVM.addressModulus)
    (hsource : I.source ≠ AccountAddress.ofNat 0)
    (hreceiver : AccountAddress.ofNat (transferReceiverWord I).toNat ≠ AccountAddress.ofNat 0)
    (henough : (transferAmountWord I).toNat ≤
      (transferFromBalanceWord (initState σ g A I) I).toNat)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) ⟨209⟩
      [sel] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDstatic fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r661⟩ := erc6909TransferX_toTransfer hsz100 hsize hszhi hcanonReceiver hreach
  rw [transferEnough_eq] at henough
  exact erc6909Transfer661Static r661 erc6909Mem_free (transferSenderWord_canonical I)
    (transferSenderWord_ne_zero hsource) hcanonReceiver
    (fun h0 => hreceiver ((accountAddress_ofNat_zero_iff hcanonReceiver).mpr h0)) henough hpf
    (by rd_stack)

/-- `_update`'s credit overflows and reverts with `Panic(0x11)`. -/
theorem erc6909TransferX_overflow {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4) (hperm : I.perm = true)
    (hcanonReceiver : (transferReceiverWord I).toNat < EVM.addressModulus)
    (hsource : I.source ≠ AccountAddress.ofNat 0)
    (hreceiver : AccountAddress.ofNat (transferReceiverWord I).toNat ≠ AccountAddress.ofNat 0)
    (henough : (transferAmountWord I).toNat ≤
      (transferFromBalanceWord (initState σ g A I) I).toNat)
    (hover : UInt256.size ≤ transferNewToNat (initState σ g A I) I)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) ⟨209⟩
      [sel] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r661⟩ := erc6909TransferX_toTransfer hsz100 hsize hszhi hcanonReceiver hreach
  rw [transferNewToNat_eq hcanonReceiver henough] at hover
  rw [transferEnough_eq] at henough
  exact erc6909Transfer661Overflow r661 erc6909Mem_free (transferSenderWord_canonical I)
    (transferSenderWord_ne_zero hsource) hcanonReceiver
    (fun h0 => hreceiver ((accountAddress_ofNat_zero_iff hcanonReceiver).mpr h0)) henough
    hover hperm (by rd_stack)

open erc6909BenchBlocks in
/-- `transfer` debits the sender, credits the receiver, emits `Transfer` and returns `true`
    (blocks 512, 193, 165). -/
theorem erc6909X_transfer {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4) (hperm : I.perm = true)
    (hcanonReceiver : (transferReceiverWord I).toNat < EVM.addressModulus)
    (hsource : I.source ≠ AccountAddress.ofNat 0)
    (hreceiver : AccountAddress.ofNat (transferReceiverWord I).toNat ≠ AccountAddress.ofNat 0)
    (henough : (transferAmountWord I).toNat ≤
      (transferFromBalanceWord (initState σ g A I) I).toNat)
    (hfit : transferNewToNat (initState σ g A I) I < UInt256.size)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨209⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork erc6909BenchBytecode g (initState σ g A I)
      (sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner σ (transferFromSlotI I)
          (transferDebitWord (initState σ g A I) I))
        (transferToSlot I) (transferNewToWord (initState σ g A I) I))
      (UInt256.toByteArray (⟨1⟩ : UInt256)) := by
  obtain ⟨_, _, r661⟩ := erc6909TransferX_toTransfer hsz100 hsize hszhi hcanonReceiver hreach
  have hfit' := hfit
  rw [transferNewToNat_eq hcanonReceiver henough] at hfit'
  have henough' := henough
  rw [transferEnough_eq] at henough'
  obtain ⟨_, _, _, _, hm, r512⟩ := erc6909Transfer661 r661 erc6909Mem_free
    (transferSenderWord_canonical I) (transferSenderWord_ne_zero hsource) hcanonReceiver
    (fun h0 => hreceiver ((accountAddress_ofNat_zero_iff hcanonReceiver).mpr h0)) henough'
    hfit' hperm (by jump_dest) (by rd_stack)
  have r := erc6909ReturnBool193_192 (erc6909Bench_block_512 (by rd_stack) (by jump_dest) r512)
    hm (by rd_stack)
  rwa [show UInt256.isZero (UInt256.isZero (UInt256.ofNat 1)) = ⟨1⟩ by decide,
    transferAcc_eq hcanonReceiver henough hfit] at r

theorem erc6909TransferBodyCore
    {σ A I} {g : UInt256}
    (hcode : I.code = erc6909BenchBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I (erc6909SelBytes 2))
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨209⟩
      [erc6909SelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C) :
    runtimeRefinementFor fork config contract
      σ g A I := by
  have hsz4 := erc6909TransferSelector_size hsel
  have hd := erc6909Dispatch_transfer (cd := I.calldata) hsel
  let evmE := initState σ (Sat256.ofUInt256 g) A I
  let evmS := initState σ (Sat256.ofUInt256 g) A I
  have hFromBalance : transferFromBalanceWord evmE I = transferFromBalanceWord evmS I := rfl
  have hDebit : transferDebitWord evmE I = transferDebitWord evmS I := by
    simp [transferDebitWord, hFromBalance]
  have hToBalance : transferToBalanceWord evmE I = transferToBalanceWord evmS I := by
    simp [transferToBalanceWord, transferAfterDebitState, transferFromSlot, evmE, evmS,
      initState, transferDebitWord, hDebit]
  have hNewToNat : transferNewToNat evmE I = transferNewToNat evmS I := by
    simp [transferNewToNat, hToBalance]
  have hNewToWord : transferNewToWord evmE I = transferNewToWord evmS I := by
    simp [transferNewToWord, hNewToNat]
  by_cases hsz100 : 100 ≤ I.calldata.size
  · by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · by_cases hcanonReceiver : (transferReceiverWord I).toNat < EVM.addressModulus
      · have hdec := erc6909Decode_transfer_ok (I := I) hsz100 hbig hcanonReceiver
        by_cases hsource : I.source = AccountAddress.ofNat 0
        · have hbody := erc6909TransferBodyReverts_sender_zero (fork := fork) evmS I
            (by simp only [evmS, initState]; exact hwv)
            (by simpa [evmS, initState, zeroAccountAddress] using hsource)
          exact (erc6909TransferX_revert_sender_zero (g := Sat256.ofUInt256 g)
              hsz100 hsize hbig hcanonReceiver hsource hreach)
            |>.reEquivExecutionRevert hcode hd hdec hbody
        · by_cases hreceiver :
            AccountAddress.ofNat (transferReceiverWord I).toNat = AccountAddress.ofNat 0
          · have hbody := erc6909TransferBodyReverts_receiver_zero (fork := fork) evmS I
              (by simp only [evmS, initState]; exact hwv)
              (by simpa [evmS, initState, zeroAccountAddress] using hsource)
              (by simpa [zeroAccountAddress] using hreceiver)
            exact (erc6909TransferX_revert_receiver_zero (g := Sat256.ofUInt256 g)
                hsz100 hsize hbig hcanonReceiver hsource hreceiver hreach)
              |>.reEquivExecutionRevert hcode hd hdec hbody
          · by_cases henough : (transferAmountWord I).toNat ≤
              (transferFromBalanceWord
                (initState σ (Sat256.ofUInt256 g) A I) I).toNat
            · by_cases hperm : I.perm = true
              swap
              · -- static mode: both sides halt at the sender debit
                have hpf : I.perm = false := by simpa using hperm
                have hbody := erc6909TransferBodyStatic (fork := fork) evmS I
                  (by simp only [evmS, initState]; exact hwv)
                  (by simpa [evmS, initState, zeroAccountAddress] using hsource)
                  (by simpa [zeroAccountAddress] using hreceiver)
                  (by simpa [evmE, hFromBalance] using henough)
                  (by simp only [evmS, initState]; exact hpf)
                exact (erc6909TransferX_static (g := Sat256.ofUInt256 g)
                    hsz100 hsize hbig hpf hcanonReceiver hsource hreceiver henough hreach)
                  |>.reEquivStaticHalt hcode hd hdec hbody
              by_cases hfit :
                transferNewToNat
                    (initState σ (Sat256.ofUInt256 g) A I) I <
                  UInt256.size
              · have henoughS :
                    (transferAmountWord I).toNat ≤ (transferFromBalanceWord evmS I).toNat := by
                  simpa [evmE, hFromBalance] using henough
                have hfitS : transferNewToNat evmS I < UInt256.size := by
                  simpa [evmE, hNewToNat] using hfit
                have hbody := erc6909TransferBodyReturns (fork := fork) (hperm := by assumption) evmS I
                  (by simp only [evmS, initState]; exact hwv)
                  (by simpa [evmS, initState, zeroAccountAddress] using hsource)
                  (by simpa [zeroAccountAddress] using hreceiver) henoughS hfitS
                exact (erc6909X_transfer (g := Sat256.ofUInt256 g)
                    hsz100 hsize hbig hperm hcanonReceiver hsource hreceiver henough hfit
                    hreach)
                  |>.reEquivExecutionGen hcode hd hdec hbody
                    (by simp [evmS, initState, transferPostState, transferAfterDebitState,
                      transferFromBalanceWord, transferDebitWord, transferNewToWord,
                      transferFromSlot, transferToSlot, transferFromSlotI,
                      Stele.EVM.storageLoad, State.lookupAccount, Account.lookupStorage,
                      storageStore_accountMap])
                    (returnEquiv_of_encode (by simpa [boolTy] using boolTrueReturnEncoding))
              · have hover :
                    UInt256.size ≤
                      transferNewToNat
                        (initState σ (Sat256.ofUInt256 g) A I) I := by
                  omega
                have henoughS :
                    (transferAmountWord I).toNat ≤ (transferFromBalanceWord evmS I).toNat := by
                  simpa [evmE, hFromBalance] using henough
                have hoverS : UInt256.size ≤ transferNewToNat evmS I := by
                  simpa [evmE, hNewToNat] using hover
                have hbody := erc6909TransferBodyReverts_overflow (fork := fork) (hperm := by assumption) evmS I
                  (by simp only [evmS, initState]; exact hwv)
                  (by simpa [evmS, initState, zeroAccountAddress] using hsource)
                  (by simpa [zeroAccountAddress] using hreceiver) henoughS hoverS
                exact (erc6909TransferX_overflow (g := Sat256.ofUInt256 g)
                    hsz100 hsize hbig hperm hcanonReceiver hsource hreceiver henough hover
                    hreach)
                  |>.reEquivExecutionRevert hcode hd hdec hbody
            · have hlt :
                  (transferFromBalanceWord
                      (initState σ (Sat256.ofUInt256 g) A I) I).toNat <
                    (transferAmountWord I).toNat := by
                omega
              have hltS :
                  (transferFromBalanceWord evmS I).toNat < (transferAmountWord I).toNat := by
                simpa [evmE, hFromBalance] using hlt
              have hbody := erc6909TransferBodyReverts_insufficient (fork := fork) evmS I
                (by simp only [evmS, initState]; exact hwv)
                (by simpa [evmS, initState, zeroAccountAddress] using hsource)
                (by simpa [zeroAccountAddress] using hreceiver) hltS
              exact (erc6909TransferX_insufficient (g := Sat256.ofUInt256 g)
                  hsz100 hsize hbig hcanonReceiver hsource hreceiver hlt hreach)
                |>.reEquivExecutionRevert hcode hd hdec hbody
      · have hdec := erc6909Decode_transfer_none_noncanon_receiver (I := I)
          hsz100 hbig hcanonReceiver
        have hnc : UInt256.eq (transferReceiverWord I)
            (UInt256.land (transferReceiverWord I) solcAddrMask) = ⟨0⟩ :=
          uInt256_eq_zero_of_ne
            (fun he => hcanonReceiver (solcAddrCanonical_of_clean he))
        exact (erc6909TransferX_noncanon_receiver (g := Sat256.ofUInt256 g)
            hsz100 hsize hbig hnc hreach)
          |>.reEquivDecodingFailed hcode hd hdec
    · have hbigge : 2 ^ 255 + 4 ≤ I.calldata.size := by omega
      have hdec := erc6909Decode_transfer_none_huge (I := I) hbigge
      exact (erc6909TransferX_hugearg (g := Sat256.ofUInt256 g)
          hsize hbigge hreach)
        |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 100 := by omega
    have hdec := erc6909Decode_transfer_none_short (I := I) hsz4 hshort
    exact (erc6909TransferX_shortarg (g := Sat256.ofUInt256 g)
        hsz4 hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hd hdec

end OpenZeppelinBench.ERC6909
