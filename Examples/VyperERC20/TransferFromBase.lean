import Reasoning.ABIComposite
import Examples.VyperERC20.Transfer

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false

namespace VyperERC20

/-! ## Source-level body for `transferFrom(address,address,uint256)` -/

/-- The raw ABI word for `transferFrom`'s `from` argument. -/
abbrev transferFromFromWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 4

/-- The raw ABI word for `transferFrom`'s `to` argument. -/
abbrev transferFromToWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 36

/-- The raw ABI word for `transferFrom`'s `value` argument. -/
abbrev transferFromValueWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 68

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
  (transferFromStoreCurrentAllowance evm I).insert "fromBalance"
    (transferFromFromBalanceValue evm I)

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
  (transferFromStoreFromBalance evm I).insert "toBalance"
    (transferFromToBalanceValue evm I)

def transferFromNewToNat (evm : EVM.State) (I : ExecutionEnv) : ℕ :=
  (transferFromToBalanceWord evm I).toNat + (transferFromValueWord I).toNat

def transferFromNewToWord (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat (transferFromNewToNat evm I)

abbrev transferFromNewToValue (evm : EVM.State) (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (transferFromNewToNat evm I))

abbrev transferFromStoreNewToBalance (evm : EVM.State) (I : ExecutionEnv) : Store :=
  (transferFromStoreToBalance evm I).insert "newToBalance" (transferFromNewToValue evm I)

def transferFromPostState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  Stele.EVM.storageStore (transferFromAfterBalanceState evm I) evm.executionEnv.codeOwner
    (transferFromToSlot I) (transferFromNewToWord evm I)

theorem transferFromNewToWord_toNat (evm : EVM.State) (I : ExecutionEnv)
    (hfit : transferFromNewToNat evm I < UInt256.size) :
    (transferFromNewToWord evm I).toNat = transferFromNewToNat evm I := by
  unfold transferFromNewToWord
  exact ulit_toNat' _ hfit

def transferFromCurrentAllowanceRaw (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  Option.option (⟨0⟩ : UInt256)
    (fun ac => ac.storage.getD (transferFromAllowanceSlotI I) ⟨0⟩)
    (σ.get? I.codeOwner)

def transferFromFromBalanceRaw (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  Option.option (⟨0⟩ : UInt256)
    (fun ac => ac.storage.getD (transferFromFromSlot I) ⟨0⟩)
    (σ.get? I.codeOwner)

def transferFromFromBalanceRawAfterAllowance
    (σ : AccountMap) (I : ExecutionEnv) (allowanceDebit : UInt256) : UInt256 :=
  Option.option (⟨0⟩ : UInt256)
    (fun ac => ac.storage.getD (transferFromFromSlot I) ⟨0⟩)
    ((sstoreAccountMap I.codeOwner σ (transferFromAllowanceSlotI I) allowanceDebit).get? I.codeOwner)

def transferFromToBalanceRawAfterBalance
    (σ : AccountMap) (I : ExecutionEnv)
    (allowanceDebit balanceDebit : UInt256) : UInt256 :=
  Option.option (⟨0⟩ : UInt256)
    (fun ac => ac.storage.getD (transferFromToSlot I) ⟨0⟩)
    ((sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner σ (transferFromAllowanceSlotI I) allowanceDebit)
        (transferFromFromSlot I) balanceDebit).get? I.codeOwner)

def transferFromAccountMapAfterAllowanceI
    (σ : AccountMap) (I : ExecutionEnv) (allowanceDebit : UInt256) : AccountMap :=
  sstoreAccountMap I.codeOwner σ (transferFromAllowanceSlotI I) allowanceDebit

def transferFromAccountMapAfterBalanceI
    (σ : AccountMap) (I : ExecutionEnv)
    (allowanceDebit balanceDebit : UInt256) : AccountMap :=
  sstoreAccountMap I.codeOwner
    (transferFromAccountMapAfterAllowanceI σ I allowanceDebit)
    (transferFromFromSlot I) balanceDebit

def transferFromAccountMapAfterToI
    (σ : AccountMap) (I : ExecutionEnv)
    (allowanceDebit balanceDebit newTo : UInt256) : AccountMap :=
  sstoreAccountMap I.codeOwner
    (transferFromAccountMapAfterBalanceI σ I allowanceDebit balanceDebit)
    (transferFromToSlot I) newTo

theorem transferFromCurrentAllowanceRaw_initState {σ A I} {g : Sat256} :
    transferFromCurrentAllowanceRaw σ I =
      transferFromCurrentAllowanceWord (initState σ g A I) I := by
  simpa [transferFromCurrentAllowanceRaw, transferFromCurrentAllowanceWord,
    transferFromAllowanceSlot, transferFromAllowanceSlotI, initState, Stele.EVM.storageLoad,
    State.lookupAccount, Account.lookupStorage]

theorem transferFromFromBalanceRaw_initState {σ A I} {g : Sat256} :
    transferFromFromBalanceRaw σ I =
      transferFromFromBalanceWord (initState σ g A I) I := by
  simpa [transferFromFromBalanceRaw, transferFromFromBalanceWord,
    transferFromFromSlot, initState, Stele.EVM.storageLoad, State.lookupAccount,
    Account.lookupStorage]

theorem transferFromFromBalanceRawAfterAllowance_initState
    {σ A I} {g : Sat256} :
    transferFromFromBalanceRawAfterAllowance σ I
        (transferFromAllowanceDebitWord (initState σ g A I) I) =
      transferFromFromBalanceWord (transferFromAfterAllowanceState (initState σ g A I) I) I := by
  let evm0 := initState σ g A I
  have hcodeOwner :
      (transferFromAfterAllowanceState evm0 I).executionEnv.codeOwner = I.codeOwner := by
    simpa [evm0, initState] using transferFromAfterAllowance_codeOwner (evm := evm0) (I := I)
  unfold transferFromFromBalanceWord Stele.EVM.storageLoad
  rw [hcodeOwner]
  simpa [evm0, transferFromFromBalanceRawAfterAllowance, transferFromAfterAllowanceState,
    transferFromAllowanceSlot, transferFromAllowanceSlotI, initState, State.lookupAccount,
    Account.lookupStorage, storageStore_accountMap]

theorem transferFromToBalanceRawAfterBalance_initState
    {σ A I} {g : Sat256} :
    transferFromToBalanceRawAfterBalance σ I
        (transferFromAllowanceDebitWord (initState σ g A I) I)
        (transferFromBalanceDebitWord
          (transferFromAfterAllowanceState (initState σ g A I) I) I) =
      transferFromToBalanceWord (initState σ g A I) I := by
  simpa [transferFromToBalanceRawAfterBalance, transferFromToBalanceWord,
    transferFromAfterBalanceState, transferFromAfterAllowanceState,
    transferFromAfterBalance_codeOwner, transferFromAfterAllowance_codeOwner,
    transferFromAllowanceSlot, transferFromAllowanceSlotI, initState, Stele.EVM.storageLoad,
    State.lookupAccount, Account.lookupStorage, storageStore_accountMap]


theorem erc20Decode_transferFrom_ok {I : ExecutionEnv}
    (hsz100 : 100 ≤ I.calldata.size)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus) :
    decodeCalldataWithMode DecodeMode.vyper (transferFromTransition.params.map Param.name)
      (transitionSignature transferFromTransition).paramTypes I.calldata =
        some (transferFromStore I) := by
  show decodeCalldataWithMode DecodeMode.vyper ["from", "to", "value"] [addr, addr, uint256]
    I.calldata = _
  simpa [addr, uint256, abiUInt256, transferFromStore, transferFromFromValue,
    transferFromToValue, transferFromValueValue, transferFromFromWord, transferFromToWord,
    transferFromValueWord, calldataWord]
    using! decodeCalldataWithMode_vyper_address_address_uint256_ok
      (cd := I.calldata) (x := "from") (y := "to") (z := "value")
      hsz100 hcanonFrom hcanonTo

theorem erc20Decode_transferFrom_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 100) :
    decodeCalldataWithMode DecodeMode.vyper (transferFromTransition.params.map Param.name)
      (transitionSignature transferFromTransition).paramTypes I.calldata = none := by
  show decodeCalldataWithMode DecodeMode.vyper ["from", "to", "value"] [addr, addr, uint256]
    I.calldata = none
  simpa [addr, uint256, abiUInt256]
    using! decodeCalldataWithMode_vyper_address_address_uint256_none_short
      (cd := I.calldata) (x := "from") (y := "to") (z := "value") hsz4 hshort

theorem erc20Decode_transferFrom_none_noncanon_from {I : ExecutionEnv}
    (hsz100 : 100 ≤ I.calldata.size)
    (hnc : ¬ (transferFromFromWord I).toNat < EVM.addressModulus) :
    decodeCalldataWithMode DecodeMode.vyper (transferFromTransition.params.map Param.name)
      (transitionSignature transferFromTransition).paramTypes I.calldata = none := by
  show decodeCalldataWithMode DecodeMode.vyper ["from", "to", "value"] [addr, addr, uint256]
    I.calldata = none
  simpa [addr, uint256, abiUInt256, calldataWord, transferFromFromWord]
    using! decodeCalldataWithMode_vyper_address_address_uint256_none_noncanon0
      (cd := I.calldata) (x := "from") (y := "to") (z := "value")
      hsz100 hnc

theorem erc20Decode_transferFrom_none_noncanon_to {I : ExecutionEnv}
    (hsz100 : 100 ≤ I.calldata.size)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hnc : ¬ (transferFromToWord I).toNat < EVM.addressModulus) :
    decodeCalldataWithMode DecodeMode.vyper (transferFromTransition.params.map Param.name)
      (transitionSignature transferFromTransition).paramTypes I.calldata = none := by
  show decodeCalldataWithMode DecodeMode.vyper ["from", "to", "value"] [addr, addr, uint256]
    I.calldata = none
  simpa [addr, uint256, abiUInt256, calldataWord, transferFromFromWord, transferFromToWord]
    using! decodeCalldataWithMode_vyper_address_address_uint256_none_noncanon1
      (cd := I.calldata) (x := "from") (y := "to") (z := "value")
      hsz100 hcanonFrom hnc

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

theorem transferFromStoreFromBalance_fromBalance (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreFromBalance evm I).get? "fromBalance" =
      some (transferFromFromBalanceValue evm I) := by
  rw [transferFromStoreFromBalance, store_get_self]

theorem transferFromStoreFromBalance_currentAllowance (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreFromBalance evm I).get? "currentAllowance" =
      some (transferFromCurrentAllowanceValue evm I) := by
  rw [transferFromStoreFromBalance, store_get_ne _ _ (by decide),
    transferFromStoreCurrentAllowance_currentAllowance]

theorem transferFromStoreFromBalance_value (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreFromBalance evm I).get? "value" =
      some (transferFromValueValue I) := by
  rw [transferFromStoreFromBalance, store_get_ne _ _ (by decide),
    transferFromStoreCurrentAllowance_value]

theorem transferFromStoreFromBalance_from (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreFromBalance evm I).get? "from" =
      some (transferFromFromValue I) := by
  rw [transferFromStoreFromBalance, store_get_ne _ _ (by decide),
    transferFromStoreCurrentAllowance_from]

theorem transferFromStoreFromBalance_to (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreFromBalance evm I).get? "to" = some (transferFromToValue I) := by
  rw [transferFromStoreFromBalance, store_get_ne _ _ (by decide),
    transferFromStoreCurrentAllowance_to]

theorem transferFromStoreFromBalance_allowance (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreFromBalance evm I).get? "allowance" = none := by
  rw [transferFromStoreFromBalance, store_get_ne _ _ (by decide),
    transferFromStoreCurrentAllowance_allowance]

theorem transferFromStoreFromBalance_balanceOf (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreFromBalance evm I).get? "balanceOf" = none := by
  rw [transferFromStoreFromBalance, store_get_ne _ _ (by decide),
    transferFromStoreCurrentAllowance]
  rw [store_get_ne _ _ (by decide), transferFromStore_balanceOf]

theorem transferFromStoreToBalance_toBalance (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreToBalance evm I).get? "toBalance" =
      some (transferFromToBalanceValue evm I) := by
  rw [transferFromStoreToBalance, store_get_self]

theorem transferFromStoreToBalance_value (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreToBalance evm I).get? "value" =
      some (transferFromValueValue I) := by
  rw [transferFromStoreToBalance, store_get_ne _ _ (by decide),
    transferFromStoreFromBalance_value]

theorem transferFromStoreToBalance_to (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreToBalance evm I).get? "to" =
      some (transferFromToValue I) := by
  rw [transferFromStoreToBalance, store_get_ne _ _ (by decide),
    transferFromStoreFromBalance_to]

theorem transferFromStoreToBalance_balanceOf (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreToBalance evm I).get? "balanceOf" = none := by
  rw [transferFromStoreToBalance, store_get_ne _ _ (by decide),
    transferFromStoreFromBalance_balanceOf]

theorem transferFromStoreNewToBalance_newToBalance (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreNewToBalance evm I).get? "newToBalance" =
      some (transferFromNewToValue evm I) := by
  rw [transferFromStoreNewToBalance, store_get_self]

theorem transferFromStoreNewToBalance_to (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreNewToBalance evm I).get? "to" =
      some (transferFromToValue I) := by
  rw [transferFromStoreNewToBalance, store_get_ne _ _ (by decide),
    transferFromStoreToBalance, store_get_ne _ _ (by decide),
    transferFromStoreFromBalance_to]

theorem transferFromStoreNewToBalance_from (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreNewToBalance evm I).get? "from" =
      some (transferFromFromValue I) := by
  rw [transferFromStoreNewToBalance, store_get_ne _ _ (by decide),
    transferFromStoreToBalance, store_get_ne _ _ (by decide),
    transferFromStoreFromBalance_from]

theorem transferFromStoreNewToBalance_value (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreNewToBalance evm I).get? "value" =
      some (transferFromValueValue I) := by
  rw [transferFromStoreNewToBalance, store_get_ne _ _ (by decide),
    transferFromStoreToBalance_value]

theorem transferFromStoreNewToBalance_balanceOf (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreNewToBalance evm I).get? "balanceOf" = none := by
  rw [transferFromStoreNewToBalance, store_get_ne _ _ (by decide),
    transferFromStoreToBalance, store_get_ne _ _ (by decide),
    transferFromStoreFromBalance_balanceOf]

theorem evalExpr_transferFrom_from (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config { contract := erc20Contract, locals := transferFromStore I } evm
      (.var "from") = .ok (transferFromFromValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferFromStore_from]

theorem evalExpr_transferFrom_from_currentAllowance
    (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferFromStoreCurrentAllowance evm I } evm'
      (.var "from") = .ok (transferFromFromValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferFromStoreCurrentAllowance_from]

theorem evalExpr_transferFrom_from_fromBalance
    (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I } evm'
      (.var "from") = .ok (transferFromFromValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferFromStoreFromBalance_from]

theorem evalExpr_transferFrom_to_fromBalance
    (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I } evm'
      (.var "to") = .ok (transferFromToValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferFromStoreFromBalance_to]

theorem evalExpr_transferFrom_to_newToBalance
    (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferFromStoreNewToBalance evm I } evm'
      (.var "to") = .ok (transferFromToValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferFromStoreNewToBalance_to]

theorem evalExpr_transferFrom_from_newToBalance (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferFromStoreNewToBalance evm I } evm'
      (.var "from") = .ok (transferFromFromValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferFromStoreNewToBalance_from]

theorem evalExpr_transferFrom_value_newToBalance (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferFromStoreNewToBalance evm I } evm'
      (.var "value") = .ok (transferFromValueValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferFromStoreNewToBalance_value]

/-- The `Transfer(from, to, value)` event arguments of the shared ERC20 spec. -/
theorem evalExprs_transferFrom_event (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExprs? vyperERC20Config
      { contract := erc20Contract, locals := transferFromStoreNewToBalance evm I } evm'
      [.var "from", .var "to", .var "value"]
      = .ok [transferFromFromValue I, transferFromToValue I, transferFromValueValue I] := by
  simp [evalExprs?, evalExpr_transferFrom_from_newToBalance, evalExpr_transferFrom_to_newToBalance,
    evalExpr_transferFrom_value_newToBalance, EvalResult.bind, bind, pure]

theorem evalExpr_transferFrom_value (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config { contract := erc20Contract, locals := transferFromStore I } evm
      (.var "value") = .ok (transferFromValueValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferFromStore_value]

theorem evalExpr_transferFrom_value_fromBalance
    (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I } evm'
      (.var "value") = .ok (transferFromValueValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferFromStoreFromBalance_value]

def transferFromAllowanceEvaledRef (evm : EVM.State) (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "allowance",
    steps := [.mindex (.address (AccountAddress.ofNat (transferFromFromWord I).toNat)),
      .mindex (.address evm.executionEnv.source)] }

theorem evalStorageRef_transferFrom_allowance (evm : EVM.State) (I : ExecutionEnv) :
  evalStorageRef vyperERC20Config { contract := erc20Contract, locals := transferFromStore I } evm
      (allowanceRef (.var "from") sender) =
        .ok (transferFromAllowanceEvaledRef evm I) := by
  simp [evalStorageRef, evalStorageRefStep, allowanceRef, ERC20.allowanceRef, sender,
    ERC20.sender, envValue, evalExpr?, transferFromAllowanceEvaledRef,
    transferFromFromValue, valueToKey?, EvalResult.seqList, EvalResult.bind,
    EvalResult.ofOption, bind, pure, evalExpr_transferFrom_from]

theorem evalExpr_transferFrom_currentAllowance (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config { contract := erc20Contract, locals := transferFromStore I } evm
      (.storage (allowanceRef (.var "from") sender)) =
        .ok (transferFromCurrentAllowanceValue evm I) := by
  rw [evalExpr_storage_vyper_scalar (hbackend := rfl) (hcheck := by rfl) (t := .int uint256Int)
    (hbase := by simpa [allowanceRef, ERC20.allowanceRef] using transferFromStore_allowance I)
    (her := evalStorageRef_transferFrom_allowance evm I)
    (hty := by simp [storageTypeAt?, transferFromAllowanceEvaledRef, erc20Contract,
      erc20StorageDecls, ERC20.erc20StorageDecls, uint256Storage,
      ERC20.uint256Storage, storageTypeStep?])
    (hloc := vyperERC20Config_storage_allowance
      (.address (AccountAddress.ofNat (transferFromFromWord I).toNat))
      (.address evm.executionEnv.source))]
  erw [storageLocLoad_uint256]
  simp [transferFromAllowanceEvaledRef, transferFromAllowanceSlot,
    transferFromCurrentAllowanceWord]

theorem evalExpr_transferFrom_require_allowance_true (evm : EVM.State) (I : ExecutionEnv)
    (henough : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord evm I).toNat) :
    evalExpr? vyperERC20Config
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
    evalExpr? vyperERC20Config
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
    evalStorageRef vyperERC20Config
      { contract := erc20Contract, locals := transferFromStoreCurrentAllowance evm I } evm'
      (balanceOfRef (.var "from")) = .ok (transferFromFromBalanceEvaledRef I) := by
  simp [evalStorageRef, evalStorageRefStep, balanceOfRef, ERC20.balanceOfRef,
    transferFromFromBalanceEvaledRef, transferFromFromValue, valueToKey?,
    EvalResult.seqList, EvalResult.bind, EvalResult.ofOption, bind, pure,
    evalExpr_transferFrom_from_currentAllowance]

theorem evalStorageRef_transferFrom_from_balance_fromBalance
    (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalStorageRef vyperERC20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I } evm'
      (balanceOfRef (.var "from")) = .ok (transferFromFromBalanceEvaledRef I) := by
  simp [evalStorageRef, evalStorageRefStep, balanceOfRef, ERC20.balanceOfRef,
    transferFromFromBalanceEvaledRef, transferFromFromValue, valueToKey?,
    EvalResult.seqList, EvalResult.bind, EvalResult.ofOption, bind, pure,
    evalExpr_transferFrom_from_fromBalance]

theorem evalExpr_transferFrom_from_balance (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferFromStoreCurrentAllowance evm I } evm
      (.storage (balanceOfRef (.var "from"))) =
        .ok (transferFromFromBalanceValue evm I) := by
  rw [evalExpr_storage_vyper_scalar (hbackend := rfl) (hcheck := by rfl) (t := .int uint256Int)
    (hbase := by
      simp only [balanceOfRef, ERC20.balanceOfRef]
      rw [transferFromStoreCurrentAllowance, store_get_ne _ _ (by decide),
        transferFromStore_balanceOf])
    (her := evalStorageRef_transferFrom_from_balance_currentAllowance evm evm I)
    (hty := by simp [storageTypeAt?, transferFromFromBalanceEvaledRef, erc20Contract,
      erc20StorageDecls, ERC20.erc20StorageDecls, uint256Storage,
      ERC20.uint256Storage, storageTypeStep?])
    (hloc := vyperERC20Config_storage_balanceOf
      (.address (AccountAddress.ofNat (transferFromFromWord I).toNat)))]
  erw [storageLocLoad_uint256]
  simp [transferFromFromBalanceEvaledRef, transferFromFromSlot, transferFromFromBalanceWord]

theorem evalExpr_transferFrom_from_balance_fromBalance
    (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I } evm'
      (.storage (balanceOfRef (.var "from"))) =
        .ok (transferFromFromBalanceValue evm' I) := by
  rw [evalExpr_storage_vyper_scalar (hbackend := rfl) (hcheck := by rfl) (t := .int uint256Int)
    (hbase := by
      simpa [balanceOfRef, ERC20.balanceOfRef] using
        transferFromStoreFromBalance_balanceOf evm I)
    (her := evalStorageRef_transferFrom_from_balance_fromBalance evm evm' I)
    (hty := by simp [storageTypeAt?, transferFromFromBalanceEvaledRef, erc20Contract,
      erc20StorageDecls, ERC20.erc20StorageDecls, uint256Storage,
      ERC20.uint256Storage, storageTypeStep?])
    (hloc := vyperERC20Config_storage_balanceOf
      (.address (AccountAddress.ofNat (transferFromFromWord I).toNat)))]
  erw [storageLocLoad_uint256]
  simp [transferFromFromBalanceEvaledRef, transferFromFromSlot, transferFromFromBalanceWord]

theorem evalExpr_transferFrom_require_from_true (evm : EVM.State) (I : ExecutionEnv)
    (henough : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord evm I).toNat) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I } evm
      (.binary .ge (.var "fromBalance") (.var "value")) = .ok (.bool true) := by
  simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [transferFromStoreFromBalance_fromBalance, transferFromStoreFromBalance_value]
  simp [evalBinaryOp?, transferFromFromBalanceValue, transferFromValueValue]
  exact henough

theorem evalExpr_transferFrom_require_from_false (evm : EVM.State) (I : ExecutionEnv)
    (hlt : (transferFromFromBalanceWord evm I).toNat <
      (transferFromValueWord I).toNat) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I } evm
      (.binary .ge (.var "fromBalance") (.var "value")) = .ok (.bool false) := by
  simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [transferFromStoreFromBalance_fromBalance, transferFromStoreFromBalance_value]
  simp [evalBinaryOp?, transferFromFromBalanceValue, transferFromValueValue]
  omega

theorem evalExpr_transferFrom_allowance_debit (evm : EVM.State) (I : ExecutionEnv)
    (henough : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord evm I).toNat) :
    evalExpr? vyperERC20Config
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
    assignStorageRef? vyperERC20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I } evm
      .storage (allowanceRef (.var "from") sender)
      (.int (Int.ofNat (transferFromAllowanceDebitWord evm I).toNat)) =
        .ok ({ contract := erc20Contract, locals := transferFromStoreFromBalance evm I },
          transferFromAfterAllowanceState evm I) := by
  simp only [allowanceRef]
  have href : evalStorageRef vyperERC20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I } evm
      { base := "allowance", steps := [.mindex (.var "from"), .mindex sender] } =
        .ok (transferFromAllowanceEvaledRef evm I) := by
    simp [evalStorageRef, evalStorageRefStep, sender, ERC20.sender, envValue, evalExpr?,
      transferFromAllowanceEvaledRef, transferFromFromValue, valueToKey?,
      EvalResult.seqList, EvalResult.bind, EvalResult.ofOption, bind, pure,
      evalExpr_transferFrom_from_fromBalance]
  apply assignStorageRef_storage_vyper_scalar (hbackend := rfl) (hcheck := by rfl)
      (hleaf := Or.inl ⟨_, rfl⟩) (ty := uint256Storage)
      (hbase := by
        simpa [allowanceRef, ERC20.allowanceRef] using
          transferFromStoreFromBalance_allowance evm I)
      (her := href)
      (hty := by simp [storageTypeAt?, transferFromAllowanceEvaledRef, erc20Contract,
        erc20StorageDecls, ERC20.erc20StorageDecls, uint256Storage,
        ERC20.uint256Storage, storageTypeStep?])
      (hloc := vyperERC20Config_storage_allowance
        (.address (AccountAddress.ofNat (transferFromFromWord I).toNat))
        (.address evm.executionEnv.source))
  erw [storageLocStore_uint256]
  simp [transferFromAfterAllowanceState, transferFromAllowanceSlot]

theorem evalExpr_transferFrom_balance_debit_raw (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config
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
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I } evm'
      (ERC20.valueInUInt256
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
    unfold ERC20.valueInUInt256
    unfold evalExpr?
  rw [evalExpr_transferFrom_balance_debit_raw evm evm' I, hsub]
  simp [EvalResult.bind, bind, pure, uint256Int, ERC20.uint256Int, hlt, hnotNeg, hnotBound]
  by_cases hnegGuard :
      (↑((transferFromFromBalanceWord evm' I).toNat -
        (transferFromValueWord I).toNat) : Int) < 0
  · exact False.elim (hnotNeg hnegGuard)
  · rw [if_neg hnegGuard]
    rw [htoNat]

theorem evalExpr_transferFrom_balance_debit_revert (evm evm' : EVM.State) (I : ExecutionEnv)
    (hlt : (transferFromFromBalanceWord evm' I).toNat <
      (transferFromValueWord I).toNat) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I } evm'
      (ERC20.valueInUInt256
        (.binary .sub (.storage (balanceOfRef (.var "from"))) (.var "value"))) = .revert := by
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
    unfold ERC20.valueInUInt256
    unfold evalExpr?
  rw [evalExpr_transferFrom_balance_debit_raw evm evm' I]
  simp [EvalResult.bind, bind, pure, uint256Int, ERC20.uint256Int, hneg, hnotEnough]

theorem transferFromAssignFrom (evm : EVM.State) (I : ExecutionEnv) :
    assignStorageRef? vyperERC20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I }
      (transferFromAfterAllowanceState evm I) .storage (balanceOfRef (.var "from"))
      (.int (Int.ofNat
        (transferFromBalanceDebitWord (transferFromAfterAllowanceState evm I) I).toNat)) =
        .ok ({ contract := erc20Contract, locals := transferFromStoreFromBalance evm I },
          transferFromAfterBalanceState evm I) := by
  simp only [balanceOfRef]
  have href := evalStorageRef_transferFrom_from_balance_fromBalance evm
    (transferFromAfterAllowanceState evm I) I
  simp only [balanceOfRef, ERC20.balanceOfRef] at href
  apply assignStorageRef_storage_vyper_scalar (hbackend := rfl) (hcheck := by rfl)
      (hleaf := Or.inl ⟨_, rfl⟩) (ty := uint256Storage)
      (hbase := by
        simpa [balanceOfRef, ERC20.balanceOfRef] using
          transferFromStoreFromBalance_balanceOf evm I)
      (her := href)
      (hty := by simp [storageTypeAt?, transferFromFromBalanceEvaledRef, erc20Contract,
        erc20StorageDecls, ERC20.erc20StorageDecls, uint256Storage,
        ERC20.uint256Storage, storageTypeStep?])
      (hloc := vyperERC20Config_storage_balanceOf
        (.address (AccountAddress.ofNat (transferFromFromWord I).toNat)))
  erw [storageLocStore_uint256]
  simp [transferFromAfterBalanceState, transferFromFromSlot, transferFromAfterAllowance_codeOwner]

def transferFromToEvaledRef (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "balanceOf",
    steps := [.mindex (.address (AccountAddress.ofNat (transferFromToWord I).toNat))] }

theorem evalStorageRef_transferFrom_to_balance_fromBalance
    (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalStorageRef vyperERC20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I } evm'
      (balanceOfRef (.var "to")) = .ok (transferFromToEvaledRef I) := by
  simp [evalStorageRef, evalStorageRefStep, balanceOfRef, ERC20.balanceOfRef,
    transferFromToEvaledRef, transferFromToValue, valueToKey?, EvalResult.seqList, EvalResult.bind,
    EvalResult.ofOption, bind, pure, evalExpr_transferFrom_to_fromBalance]

theorem evalStorageRef_transferFrom_to_balance_newToBalance
    (evm evm' : EVM.State) (I : ExecutionEnv) :
    evalStorageRef vyperERC20Config
      { contract := erc20Contract, locals := transferFromStoreNewToBalance evm I } evm'
      (balanceOfRef (.var "to")) = .ok (transferFromToEvaledRef I) := by
  simp [evalStorageRef, evalStorageRefStep, balanceOfRef, ERC20.balanceOfRef,
    transferFromToEvaledRef, transferFromToValue, valueToKey?, EvalResult.seqList, EvalResult.bind,
    EvalResult.ofOption, bind, pure, evalExpr_transferFrom_to_newToBalance]

theorem evalExpr_transferFrom_to_balance (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferFromStoreFromBalance evm I }
      (transferFromAfterBalanceState evm I) (.storage (balanceOfRef (.var "to"))) =
        .ok (transferFromToBalanceValue evm I) := by
  rw [evalExpr_storage_vyper_scalar (hbackend := rfl) (hcheck := by rfl) (t := .int uint256Int)
    (hbase := by
      simpa [balanceOfRef, ERC20.balanceOfRef] using
        transferFromStoreFromBalance_balanceOf evm I)
    (her := evalStorageRef_transferFrom_to_balance_fromBalance evm
      (transferFromAfterBalanceState evm I) I)
    (hty := by simp [storageTypeAt?, transferFromToEvaledRef, erc20Contract,
      erc20StorageDecls, ERC20.erc20StorageDecls, uint256Storage,
      ERC20.uint256Storage, storageTypeStep?])
    (hloc := vyperERC20Config_storage_balanceOf
      (.address (AccountAddress.ofNat (transferFromToWord I).toNat)))]
  erw [storageLocLoad_uint256]
  simp [transferFromToEvaledRef, transferFromToSlot, transferFromToBalanceWord,
    transferFromAfterBalance_codeOwner]

theorem evalExpr_transferFrom_newToBalance (evm : EVM.State) (I : ExecutionEnv)
    (hfit : transferFromNewToNat evm I < UInt256.size) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferFromStoreToBalance evm I }
      (transferFromAfterBalanceState evm I)
      (ERC20.valueInUInt256 (.binary .add (.var "toBalance") (.var "value"))) =
        .ok (transferFromNewToValue evm I) := by
  have hlt : ¬ Int.ofNat (transferFromNewToNat evm I) ≥ (2 : Int) ^ 256 := by
    exact not_le.mpr (Int.ofNat_lt.mpr (by simpa [UInt256.size] using hfit))
  have hnonneg : ¬ Int.ofNat (transferFromNewToNat evm I) < 0 := by
    exact not_lt_of_ge (Int.natCast_nonneg _)
  simp only [ERC20.valueInUInt256, evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [transferFromStoreToBalance_toBalance, transferFromStoreToBalance_value]
  simp [evalBinaryOp?, transferFromToBalanceValue, transferFromValueValue,
    transferFromNewToValue, transferFromNewToNat, uint256Int, ERC20.uint256Int, hlt, hnonneg]
  constructor
  · exact Int.add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  · have hfitNat :
        (transferFromToBalanceWord evm I).toNat + (transferFromValueWord I).toNat < 2 ^ 256 := by
      simpa [transferFromNewToNat, UInt256.size] using hfit
    exact Int.ofNat_lt.mpr hfitNat

theorem evalExpr_transferFrom_newToBalance_revert (evm : EVM.State) (I : ExecutionEnv)
    (hover : UInt256.size ≤ transferFromNewToNat evm I) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferFromStoreToBalance evm I }
      (transferFromAfterBalanceState evm I)
      (ERC20.valueInUInt256 (.binary .add (.var "toBalance") (.var "value"))) = .revert := by
  have hge : Int.ofNat (transferFromNewToNat evm I) ≥ (2 : Int) ^ 256 := by
    rw [UInt256.size] at hover
    exact Int.ofNat_le.mpr hover
  simp only [ERC20.valueInUInt256, evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [transferFromStoreToBalance_toBalance, transferFromStoreToBalance_value]
  simp [evalBinaryOp?, transferFromToBalanceValue, transferFromValueValue,
    transferFromNewToValue, transferFromNewToNat, uint256Int, ERC20.uint256Int]
  intro _
  simpa [transferFromNewToNat] using hge

theorem evalExpr_transferFrom_newToBalance_var (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferFromStoreNewToBalance evm I }
      (transferFromAfterBalanceState evm I) (.var "newToBalance") =
        .ok (transferFromNewToValue evm I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferFromStoreNewToBalance_newToBalance]

theorem transferFromAssignTo (evm : EVM.State) (I : ExecutionEnv)
    (hfit : transferFromNewToNat evm I < UInt256.size) :
    assignStorageRef? vyperERC20Config
      { contract := erc20Contract, locals := transferFromStoreNewToBalance evm I }
      (transferFromAfterBalanceState evm I) .storage (balanceOfRef (.var "to"))
      (transferFromNewToValue evm I) =
        .ok ({ contract := erc20Contract, locals := transferFromStoreNewToBalance evm I },
          transferFromPostState evm I) := by
  simp only [balanceOfRef]
  have href := evalStorageRef_transferFrom_to_balance_newToBalance evm
    (transferFromAfterBalanceState evm I) I
  simp only [balanceOfRef, ERC20.balanceOfRef] at href
  apply assignStorageRef_storage_vyper_scalar (hbackend := rfl) (hcheck := by rfl)
      (hleaf := Or.inl ⟨_, rfl⟩) (ty := uint256Storage)
      (hbase := by
        simpa [balanceOfRef, ERC20.balanceOfRef] using
          transferFromStoreNewToBalance_balanceOf evm I)
      (her := href)
      (hty := by simp [storageTypeAt?, transferFromToEvaledRef, erc20Contract,
        erc20StorageDecls, ERC20.erc20StorageDecls, uint256Storage,
        ERC20.uint256Storage, storageTypeStep?])
      (hloc := vyperERC20Config_storage_balanceOf
        (.address (AccountAddress.ofNat (transferFromToWord I).toNat)))
  rw [← transferFromNewToWord_toNat evm I hfit]
  erw [storageLocStore_uint256]
  simp [transferFromPostState, transferFromToSlot, transferFromAfterBalance_codeOwner]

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
    ExecTransitionBody fork vyperERC20Config erc20Contract evm (transferFromStore I)
      transferFromTransition.body
      (.returned { contract := erc20Contract, locals := transferFromStoreNewToBalance evm I }
        (transferFromPostState evm I) (some [(.bool true)])) := by
  refine ExecFuncBody.execBlockRet ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transferFrom_currentAllowance evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transferFrom_require_allowance_true evm I hallowance)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transferFrom_from_balance evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transferFrom_require_from_true evm I hbalance)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr hperm)
      (evalExpr_transferFrom_allowance_debit evm I hallowance)
      (transferFromAssignAllowance evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa [transferFromAfterAllowanceState] using hperm))
      (evalExpr_transferFrom_balance_debit evm (transferFromAfterAllowanceState evm I) I
        hbalanceDebit)
      (transferFromAssignFrom evm I)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transferFrom_to_balance evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.letDecl (evalExpr_transferFrom_newToBalance evm I hfit)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa [transferFromAfterBalanceState, transferFromAfterAllowanceState] using hperm))
      (evalExpr_transferFrom_newToBalance_var evm I)
      (transferFromAssignTo evm I hfit)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.emit
      (hperm := by simpa [transferFromPostState, transferFromAfterBalanceState, transferFromAfterAllowanceState] using hperm)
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
    ExecTransitionBody fork vyperERC20Config erc20Contract evm (transferFromStore I)
      transferFromTransition.body .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transferFrom_currentAllowance evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transferFrom_require_allowance_true evm I hallowance)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transferFrom_from_balance evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transferFrom_require_from_true evm I hbalance)) ?_
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (evalExpr_transferFrom_allowance_debit evm I hallowance)
      (transferFromAssignAllowance evm I) hperm)

theorem erc20TransferFromBodyReverts_allowance (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hlt : (transferFromCurrentAllowanceWord evm I).toNat <
      (transferFromValueWord I).toNat) :
    ExecTransitionBody fork vyperERC20Config erc20Contract evm (transferFromStore I)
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
    ExecTransitionBody fork vyperERC20Config erc20Contract evm (transferFromStore I)
      transferFromTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transferFrom_currentAllowance evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transferFrom_require_allowance_true evm I hallowance)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transferFrom_from_balance evm I)) ?_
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
    ExecTransitionBody fork vyperERC20Config erc20Contract evm (transferFromStore I)
      transferFromTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transferFrom_currentAllowance evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transferFrom_require_allowance_true evm I hallowance)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transferFrom_from_balance evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transferFrom_require_from_true evm I hbalance)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr hperm)
      (evalExpr_transferFrom_allowance_debit evm I hallowance)
      (transferFromAssignAllowance evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa [transferFromAfterAllowanceState] using hperm))
      (evalExpr_transferFrom_balance_debit evm (transferFromAfterAllowanceState evm I) I
        hbalanceDebit)
      (transferFromAssignFrom evm I)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transferFrom_to_balance evm I)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.letDeclRevert (evalExpr_transferFrom_newToBalance_revert evm I hover))

theorem erc20TransferFromBodyReverts_balanceDebit (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hallowance : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord evm I).toNat)
    (hbalance : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord evm I).toNat)
    (hltDebit : (transferFromFromBalanceWord (transferFromAfterAllowanceState evm I) I).toNat <
      (transferFromValueWord I).toNat)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork vyperERC20Config erc20Contract evm (transferFromStore I)
      transferFromTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transferFrom_currentAllowance evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transferFrom_require_allowance_true evm I hallowance)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transferFrom_from_balance evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transferFrom_require_from_true evm I hbalance)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr hperm)
      (evalExpr_transferFrom_allowance_debit evm I hallowance)
      (transferFromAssignAllowance evm I)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.assignExprRevert
      (evalExpr_transferFrom_balance_debit_revert evm (transferFromAfterAllowanceState evm I) I
        hltDebit))

/-! ## Dispatch, guards and decoding failures of `transferFrom` -/

def transferFromSelectorWord : UInt256 :=
  ⟨0x23b872dd⟩

/-- Memory after the dispatcher's lookup of bucket 2 (`transferFrom(address,address,uint256)`). -/
def transferFromDispatchMem : ByteArray :=
  vyperERC20DispatchMem 2

theorem transferFromDispatchMem_size : transferFromDispatchMem.size = 32 := by
  decide +kernel

theorem erc20TransferFromSelector_size {I : ExecutionEnv}
    (hsel : ((⟨#[0x23, 0xb8, 0x72, 0xdd]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    4 ≤ I.calldata.size :=
  calldata_size_ge_of_selIs I _ rfl hsel

theorem erc20X_transferFromReach {σ A I} {g : Sat256}
    (hcode : I.code = vyperERC20Bytecode)
    (hsel : ((⟨#[0x23, 0xb8, 0x72, 0xdd]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨331⟩
      [transferFromSelectorWord] transferFromDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C := by
  have hword : solcSelectorWord I = transferFromSelectorWord :=
    selectorWord_of_sel (by decide) hsel
  rw [← hword]
  exact vyperERC20Bucket 2 _ hcode (by rw [hword]; decide) (by decide +kernel)
    (Examples.VyperERC20.Bytecode.jumpdest_code rfl rfl)

theorem erc20TransferFromX_shortarg {σ A I} {g : Sat256}
    (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 100)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨331⟩
      [transferFromSelectorWord] transferFromDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev fork vyperERC20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  have r1 := vyperERC20Blocks.vyperERC20_block_331_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20Blocks.vyperERC20_block_343_taken (by rd_stack)
    (guard_short hsize (by decide) hshort) r1
  exact vyperERC20Blocks.vyperERC20_block_801 (by rd_stack) r2

theorem erc20TransferFromX_noncanon_from {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hsz100 : 100 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hnc : ¬ (transferFromFromWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨331⟩
      [transferFromSelectorWord] transferFromDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev fork vyperERC20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  have r1 := vyperERC20Blocks.vyperERC20_block_331_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20Blocks.vyperERC20_block_343_fallthrough (by rd_stack)
    (guard_ok hwv hsz100 hsize) r1
  have r3 := vyperERC20Blocks.vyperERC20_block_353_taken (by rd_stack)
    (fun h => hnc (u256_lt_addressModulus_of_shiftRight160_zero _ h)) r2
  exact vyperERC20Blocks.vyperERC20_block_801 (by rd_stack) r3

theorem erc20TransferFromX_noncanon_to {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hsz100 : 100 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hnc : ¬ (transferFromToWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨331⟩
      [transferFromSelectorWord] transferFromDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev fork vyperERC20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  have hF : (uInt256OfByteArray (I.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toNat <
      EVM.addressModulus := hcanonFrom
  have r1 := vyperERC20Blocks.vyperERC20_block_331_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20Blocks.vyperERC20_block_343_fallthrough (by rd_stack)
    (guard_ok hwv hsz100 hsize) r1
  have r3 := vyperERC20Blocks.vyperERC20_block_353_fallthrough (by rd_stack)
    (by exact u256_shiftRight160_zero_of_lt _ hF) r2
  have r4 := vyperERC20Blocks.vyperERC20_block_364_taken (by rd_stack)
    (fun h => hnc (u256_lt_addressModulus_of_shiftRight160_zero _ h)) r3
  exact vyperERC20Blocks.vyperERC20_block_801 (by rd_stack) r4

end VyperERC20
