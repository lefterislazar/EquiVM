import Examples.ERC20.Common

/-! # ERC20 — `transferFrom(address,address,uint256)`

The bytecode run is 178 → the `(address,address,uint256)` decoder (2098) → 199 → 613 (the allowance
check) → 805 (the balance check) → 932 → checked `-` (2552) → 944 (`SSTORE` of the allowance) → 1137
→ checked `-` → 1143 (`SSTORE` of the `from` balance) → checked `+` (2603) → 1225 (`SSTORE` of
the `to` balance) → the `uint256` encoder → 1325 (`LOG3`) → 204 → the `bool` encoder → 217
`RETURN`, all generated block summaries.  A short allowance falls through 613 into its
`Error(string)` revert (747 → 796), a short balance through 805 into 874 → 923; the re-read `from`
balance can underflow the second checked `-` and the `to` credit can overflow the checked `+`
(both panics).  In a static frame the `SSTORE` of block 944 halts: the generator emits no static
variant, so that block's prefix up to the `SSTORE` is restated here
(`erc20TransferFrom_static944`).

The Stele body runs on the entry frame and writes the executing account's storage map with
`setOwnStorage`; each write is an `SSTORE` up to `EVM.StateEquiv`. -/

namespace ERC20

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)
open Examples.ERC20.RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-! ## Arguments, slots and words -/

abbrev transferFromFromWord (cd : ByteArray) : U256 := calldataWord cd 4
abbrev transferFromToWord (cd : ByteArray) : U256 := calldataWord cd 36
abbrev transferFromValueWord (cd : ByteArray) : U256 := calldataWord cd 68

abbrev transferFromFromValue (cd : ByteArray) : Value :=
  .address (toAddressMasked (transferFromFromWord cd))
abbrev transferFromToValue (cd : ByteArray) : Value :=
  .address (toAddressMasked (transferFromToWord cd))
abbrev transferFromValueValue (cd : ByteArray) : Value :=
  .int (Int.ofNat (transferFromValueWord cd).toNat)

abbrev transferFromStore (cd : ByteArray) : Store :=
  (((∅ : Store).insert "from" (transferFromFromValue cd)).insert "to"
    (transferFromToValue cd)).insert "value" (transferFromValueValue cd)

/-- The slot of `allowance[from][caller]`. -/
def transferFromAllowanceSlot (caller : Address) (cd : ByteArray) : U256 :=
  erc20AllowanceSlot (.address (toAddressMasked (transferFromFromWord cd))) (.address caller)

def transferFromFromSlot (cd : ByteArray) : U256 :=
  erc20BalanceOfSlot (.address (toAddressMasked (transferFromFromWord cd)))

def transferFromToSlot (cd : ByteArray) : U256 :=
  erc20BalanceOfSlot (.address (toAddressMasked (transferFromToWord cd)))

/-! Slot-map side: `s` is the storage map of the executing account at entry, `caller` the
spender. -/

def transferFromCurrentAllowanceOf (s : SlotMap) (caller : Address) (cd : ByteArray) : U256 :=
  s.load (transferFromAllowanceSlot caller cd)

abbrev transferFromCurrentAllowanceValue (ca : U256) : Value := .int (Int.ofNat ca.toNat)

/-- The locals after `let currentAllowance = allowance[from][msg.sender]`. -/
abbrev transferFromStoreCurrentAllowance (ca : U256) (cd : ByteArray) : Store :=
  (transferFromStore cd).insert "currentAllowance" (transferFromCurrentAllowanceValue ca)

def transferFromFromBalanceOf (s : SlotMap) (cd : ByteArray) : U256 :=
  s.load (transferFromFromSlot cd)

def transferFromAllowanceDebitOf (s : SlotMap) (caller : Address) (cd : ByteArray) : U256 :=
  transferFromCurrentAllowanceOf s caller cd - transferFromValueWord cd

/-- The storage map after the allowance debit. -/
def transferFromAllowanceSlots (s : SlotMap) (caller : Address) (cd : ByteArray) : SlotMap :=
  s.store (transferFromAllowanceSlot caller cd) (transferFromAllowanceDebitOf s caller cd)

def transferFromBalanceDebitOf (s : SlotMap) (cd : ByteArray) : U256 :=
  transferFromFromBalanceOf s cd - transferFromValueWord cd

/-- The storage map after the `from` balance debit. -/
def transferFromAfterBalanceSlots (s : SlotMap) (caller : Address) (cd : ByteArray) : SlotMap :=
  (transferFromAllowanceSlots s caller cd).store (transferFromFromSlot cd)
    (transferFromBalanceDebitOf (transferFromAllowanceSlots s caller cd) cd)

def transferFromToBalanceOf (s : SlotMap) (caller : Address) (cd : ByteArray) : U256 :=
  (transferFromAfterBalanceSlots s caller cd).load (transferFromToSlot cd)

def transferFromNewToNatOf (s : SlotMap) (caller : Address) (cd : ByteArray) : Nat :=
  (transferFromToBalanceOf s caller cd).toNat + (transferFromValueWord cd).toNat

def transferFromNewToWordOf (s : SlotMap) (caller : Address) (cd : ByteArray) : U256 :=
  transferFromToBalanceOf s caller cd + transferFromValueWord cd

/-- The storage map after `transferFrom`. -/
def transferFromPostSlots (s : SlotMap) (caller : Address) (cd : ByteArray) : SlotMap :=
  (transferFromAfterBalanceSlots s caller cd).store (transferFromToSlot cd)
    (transferFromNewToWordOf s caller cd)

theorem transferFromNewToWordOf_toNat (s : SlotMap) (caller : Address) (cd : ByteArray)
    (hfit : transferFromNewToNatOf s caller cd < 2 ^ 256) :
    (transferFromNewToWordOf s caller cd).toNat = transferFromNewToNatOf s caller cd :=
  BitVec.toNat_add_of_lt hfit

/-! Frame side: the frames the Stele body passes through. -/

section Frames

variable {Meter : Type}

def transferFromAfterAllowance (evm : Evm fork Meter) (cd : ByteArray) : Evm fork Meter :=
  setOwnStorage evm (transferFromAllowanceSlots (ownStorage evm) evm.message.caller cd)

def transferFromAfterDebit (evm : Evm fork Meter) (cd : ByteArray) : Evm fork Meter :=
  setOwnStorage (transferFromAfterAllowance evm cd)
    ((ownStorage (transferFromAfterAllowance evm cd)).store (transferFromFromSlot cd)
      ((ownStorage (transferFromAfterAllowance evm cd)).load (transferFromFromSlot cd) -
        transferFromValueWord cd))

def transferFromAfterCredit (evm : Evm fork Meter) (cd : ByteArray) : Evm fork Meter :=
  setOwnStorage (transferFromAfterDebit evm cd)
    ((ownStorage (transferFromAfterDebit evm cd)).store (transferFromToSlot cd)
      ((ownStorage (transferFromAfterDebit evm cd)).load (transferFromToSlot cd) +
        transferFromValueWord cd))

theorem ownStorage_transferFromAfterAllowance_load (evm : Evm fork Meter) (cd : ByteArray)
    (k : U256) :
    (ownStorage (transferFromAfterAllowance evm cd)).load k =
      (transferFromAllowanceSlots (ownStorage evm) evm.message.caller cd).load k :=
  load_ownStorage_setOwnStorage _ _ _

theorem ownStorage_transferFromAfterDebit_load (evm : Evm fork Meter) (cd : ByteArray)
    (k : U256) :
    (ownStorage (transferFromAfterDebit evm cd)).load k =
      (transferFromAfterBalanceSlots (ownStorage evm) evm.message.caller cd).load k := by
  rw [transferFromAfterDebit, load_ownStorage_setOwnStorage, SlotMap.load_store,
    ownStorage_transferFromAfterAllowance_load, ownStorage_transferFromAfterAllowance_load,
    transferFromAfterBalanceSlots, SlotMap.load_store]
  rfl

/-- The storage map the body leaves reads as `transferFromPostSlots`. -/
theorem ownStorage_transferFromAfterCredit_load (evm : Evm fork Meter) (cd : ByteArray)
    (k : U256) :
    (ownStorage (transferFromAfterCredit evm cd)).load k =
      (transferFromPostSlots (ownStorage evm) evm.message.caller cd).load k := by
  rw [transferFromAfterCredit, load_ownStorage_setOwnStorage, SlotMap.load_store,
    ownStorage_transferFromAfterDebit_load, ownStorage_transferFromAfterDebit_load,
    transferFromPostSlots, SlotMap.load_store]
  rfl

@[simp] theorem transferFromAfterCredit_message (evm : Evm fork Meter) (cd : ByteArray) :
    (transferFromAfterCredit evm cd).message = evm.message := rfl

end Frames

/-! ## ABI decoding -/

theorem erc20Decode_transferFrom_ok {cd : ByteArray}
    (hsz100 : 100 ≤ cd.size) (hbig : cd.size < 2 ^ 255 + 4)
    (hcanon0 : (transferFromFromWord cd).toNat < 2 ^ 160)
    (hcanon1 : (transferFromToWord cd).toNat < 2 ^ 160) :
    decodeCalldata (transferFromTransition.params.map Param.name)
      (transitionSignature transferFromTransition).paramTypes cd =
        some (transferFromStore cd) := by
  show decodeCalldata ["from", "to", "value"] [.elem .address, .elem .address, abiUInt256] cd = _
  rw [decodeCalldata_address_address_uint256_ok hsz100 hbig (addressModulus_eq ▸ hcanon0)
    (addressModulus_eq ▸ hcanon1), toBE_twenty_eq_toAddressMasked, toBE_twenty_eq_toAddressMasked]

theorem erc20Decode_transferFrom_none_short {cd : ByteArray}
    (hsz4 : 4 ≤ cd.size) (hshort : cd.size < 100) :
    decodeCalldata (transferFromTransition.params.map Param.name)
      (transitionSignature transferFromTransition).paramTypes cd = none :=
  decodeCalldata_address_address_uint256_none_short hsz4 hshort

theorem erc20Decode_transferFrom_none_noncanon_from {cd : ByteArray}
    (hsz100 : 100 ≤ cd.size) (hbig : cd.size < 2 ^ 255 + 4)
    (hnc : ¬ (transferFromFromWord cd).toNat < 2 ^ 160) :
    decodeCalldata (transferFromTransition.params.map Param.name)
      (transitionSignature transferFromTransition).paramTypes cd = none :=
  decodeCalldata_address_address_uint256_none_noncanon0 hsz100 hbig (addressModulus_eq ▸ hnc)

theorem erc20Decode_transferFrom_none_noncanon_to {cd : ByteArray}
    (hsz100 : 100 ≤ cd.size) (hbig : cd.size < 2 ^ 255 + 4)
    (hcanon0 : (transferFromFromWord cd).toNat < 2 ^ 160)
    (hnc : ¬ (transferFromToWord cd).toNat < 2 ^ 160) :
    decodeCalldata (transferFromTransition.params.map Param.name)
      (transitionSignature transferFromTransition).paramTypes cd = none :=
  decodeCalldata_address_address_uint256_none_noncanon1 hsz100 hbig (addressModulus_eq ▸ hcanon0)
    (addressModulus_eq ▸ hnc)

theorem erc20Decode_transferFrom_none_huge {cd : ByteArray} (hbig : 2 ^ 255 + 4 ≤ cd.size) :
    decodeCalldata (transferFromTransition.params.map Param.name)
      (transitionSignature transferFromTransition).paramTypes cd = none :=
  decodeCalldata_address_address_uint256_none_huge hbig

/-! ## The Stele body -/

section Stele

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {imms : Store}

abbrev transferFromF (cd : ByteArray) (imms : Store) : Frame :=
  { contract := erc20Contract, locals := transferFromStore cd, immutables := imms }

/-- The frame after `let currentAllowance = …`. -/
abbrev transferFromF2 (ca : U256) (cd : ByteArray) (imms : Store) : Frame :=
  { contract := erc20Contract, locals := transferFromStoreCurrentAllowance ca cd,
    immutables := imms }

theorem evalExpr_transferFrom_currentAllowance (evm : Evm fork Meter) (cd : ByteArray) :
    evalExpr? erc20Config (transferFromF cd imms) evm (.storage (allowanceRef (.var "from") sender)) =
      .ok (transferFromCurrentAllowanceValue
        (transferFromCurrentAllowanceOf (ownStorage evm) evm.message.caller cd)) :=
  evalExpr_storage_scalar_value (layout := erc20StorageLayout)
    (hbase := by simp [allowanceRef]) (t := .int uint256Int)
    (her := by
      simp [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, allowanceRef, sender,
        envValue, valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure, evalExpr?,
        Std.HashMap.getElem_insert])
    (hty := rfl) (hbackend := rfl) (hloc := erc20Config_storage_allowance _ _)
    (storageLocLoad_uint256 (ownStorage evm) _)

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem evalExpr_transferFrom_require_allowance (ca : U256) (cd : ByteArray)
    (evm : Evm fork Meter) :
    evalExpr? erc20Config (transferFromF2 ca cd imms) evm
        (.binary .ge (.var "currentAllowance") (.var "value")) =
      .ok (.bool (decide ((transferFromValueWord cd).toNat ≤ ca.toNat))) := by
  simp [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, evalBinaryOp?,
    Std.HashMap.getElem_insert]

theorem evalExpr_transferFrom_from_balance (ca : U256) (cd : ByteArray) (evm : Evm fork Meter) :
    evalExpr? erc20Config (transferFromF2 ca cd imms) evm (.storage (balanceOfRef (.var "from"))) =
      .ok (.int (Int.ofNat (transferFromFromBalanceOf (ownStorage evm) cd).toNat)) :=
  evalExpr_storage_scalar_value (layout := erc20StorageLayout)
    (hbase := by simp [balanceOfRef]) (t := .int uint256Int)
    (her := by
      simp [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, balanceOfRef,
        valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure, evalExpr?,
        Std.HashMap.getElem_insert])
    (hty := rfl) (hbackend := rfl) (hloc := erc20Config_storage_balanceOf _)
    (storageLocLoad_uint256 (ownStorage evm) _)

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem evalExpr_transferFrom_value (ca : U256) (cd : ByteArray) (evm : Evm fork Meter) :
    evalExpr? erc20Config (transferFromF2 ca cd imms) evm (.var "value") =
      .ok (transferFromValueValue cd) := by
  simp [evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert]

theorem evalExpr_transferFrom_require_from (ca : U256) (cd : ByteArray) (evm : Evm fork Meter) :
    evalExpr? erc20Config (transferFromF2 ca cd imms) evm
        (.binary .ge (.storage (balanceOfRef (.var "from"))) (.var "value")) =
      .ok (.bool (decide ((transferFromValueWord cd).toNat ≤
        (transferFromFromBalanceOf (ownStorage evm) cd).toNat))) := by
  simp only [evalExpr?, evalExpr_transferFrom_from_balance,
    evalExpr_transferFrom_value, bind, EvalResult.bind, evalBinaryOp?]
  simp

theorem evalExpr_transferFrom_allowance_debit (ca : U256) (cd : ByteArray) (evm : Evm fork Meter)
    (henough : (transferFromValueWord cd).toNat ≤ ca.toNat) :
    evalExpr? erc20Config (transferFromF2 ca cd imms) evm
        (.binary .sub (.var "currentAllowance") (.var "value")) =
      .ok (.int (Int.ofNat (ca - transferFromValueWord cd).toNat)) :=
  subSourceOk (by simp [evalExpr?, EvalResult.ofOption])
    (evalExpr_transferFrom_value ca cd evm) henough

theorem transferFromAssignAllowance (evm : Evm fork Meter) (cd : ByteArray) :
    assignStorageRef? erc20Config
        (transferFromF2 (transferFromCurrentAllowanceOf (ownStorage evm) evm.message.caller cd)
          cd imms) evm .storage (allowanceRef (.var "from") sender)
        (.int (Int.ofNat
          (transferFromAllowanceDebitOf (ownStorage evm) evm.message.caller cd).toNat)) =
      .ok (transferFromF2 (transferFromCurrentAllowanceOf (ownStorage evm) evm.message.caller cd)
        cd imms, transferFromAfterAllowance evm cd) :=
  assignStorageRef_storage_scalar (layout := erc20StorageLayout)
    (hbase := by simp [allowanceRef])
    (her := by
      simp [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, allowanceRef, sender,
        envValue, valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure, evalExpr?,
        Std.HashMap.getElem_insert])
    (hty := rfl) (hbackend := rfl) (hloc := erc20Config_storage_allowance _ _)
    (hleaf := Or.inl ⟨_, rfl⟩)
    (storageLocStore_plain (storageLocStore_uint256 (ownStorage evm) _ _))

theorem evalExpr_transferFrom_balance_debit (ca : U256) (cd : ByteArray) (evm : Evm fork Meter)
    (henough : (transferFromValueWord cd).toNat ≤
      (transferFromFromBalanceOf (ownStorage evm) cd).toNat) :
    evalExpr? erc20Config (transferFromF2 ca cd imms) evm
        (valueInUInt256 (.binary .sub (.storage (balanceOfRef (.var "from"))) (.var "value"))) =
      .ok (.int (Int.ofNat (transferFromBalanceDebitOf (ownStorage evm) cd).toNat)) :=
  checkedSubSourceOk (evalExpr_transferFrom_from_balance ca cd evm)
    (evalExpr_transferFrom_value ca cd evm) henough

theorem evalExpr_transferFrom_balance_debit_revert (ca : U256) (cd : ByteArray)
    (evm : Evm fork Meter)
    (hlt : (transferFromFromBalanceOf (ownStorage evm) cd).toNat <
      (transferFromValueWord cd).toNat) :
    evalExpr? erc20Config (transferFromF2 ca cd imms) evm
        (valueInUInt256 (.binary .sub (.storage (balanceOfRef (.var "from"))) (.var "value"))) =
      .revert :=
  checkedSubSourceUnderflow (evalExpr_transferFrom_from_balance ca cd evm)
    (evalExpr_transferFrom_value ca cd evm) hlt

theorem transferFromAssignFrom (ca : U256) (evm : Evm fork Meter) (cd : ByteArray) :
    assignStorageRef? erc20Config (transferFromF2 ca cd imms) (transferFromAfterAllowance evm cd)
        .storage (balanceOfRef (.var "from"))
        (.int (Int.ofNat (transferFromBalanceDebitOf
          (ownStorage (transferFromAfterAllowance evm cd)) cd).toNat)) =
      .ok (transferFromF2 ca cd imms, transferFromAfterDebit evm cd) :=
  assignStorageRef_storage_scalar (layout := erc20StorageLayout) (hbase := by simp [balanceOfRef])
    (her := by
      simp [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, balanceOfRef,
        valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure, evalExpr?,
        Std.HashMap.getElem_insert])
    (hty := rfl) (hbackend := rfl) (hloc := erc20Config_storage_balanceOf _)
    (hleaf := Or.inl ⟨_, rfl⟩)
    (storageLocStore_plain (storageLocStore_uint256 (ownStorage _) _ _))

theorem evalExpr_transferFrom_to_balance (ca : U256) (cd : ByteArray) (evm : Evm fork Meter) :
    evalExpr? erc20Config (transferFromF2 ca cd imms) evm (.storage (balanceOfRef (.var "to"))) =
      .ok (.int (Int.ofNat ((ownStorage evm).load (transferFromToSlot cd)).toNat)) :=
  evalExpr_storage_scalar_value (layout := erc20StorageLayout)
    (hbase := by simp [balanceOfRef]) (t := .int uint256Int)
    (her := by
      simp [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, balanceOfRef,
        valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure, evalExpr?,
        Std.HashMap.getElem_insert])
    (hty := rfl) (hbackend := rfl) (hloc := erc20Config_storage_balanceOf _)
    (storageLocLoad_uint256 (ownStorage evm) _)

theorem transferFromAssignTo (ca : U256) (evm : Evm fork Meter) (cd : ByteArray) :
    assignStorageRef? erc20Config (transferFromF2 ca cd imms) (transferFromAfterDebit evm cd)
        .storage (balanceOfRef (.var "to"))
        (.int (Int.ofNat ((ownStorage (transferFromAfterDebit evm cd)).load
          (transferFromToSlot cd) + transferFromValueWord cd).toNat)) =
      .ok (transferFromF2 ca cd imms, transferFromAfterCredit evm cd) :=
  assignStorageRef_storage_scalar (layout := erc20StorageLayout) (hbase := by simp [balanceOfRef])
    (her := by
      simp [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, balanceOfRef,
        valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure, evalExpr?,
        Std.HashMap.getElem_insert])
    (hty := rfl) (hbackend := rfl) (hloc := erc20Config_storage_balanceOf _)
    (hleaf := Or.inl ⟨_, rfl⟩)
    (storageLocStore_plain (storageLocStore_uint256 (ownStorage _) _ _))

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem evalExprs_transferFrom_event (ca : U256) (evm : Evm fork Meter) (cd : ByteArray) :
    evalExprs? erc20Config (transferFromF2 ca cd imms) evm [.var "from", .var "to", .var "value"] =
      .ok [transferFromFromValue cd, transferFromToValue cd, transferFromValueValue cd] := by
  simp [evalExprs?, evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure,
    Std.HashMap.getElem_insert]

/-! The conditions of the body, on the entry frame. -/

abbrev transferFromAllowanceEnough (evm : Evm fork Meter) (cd : ByteArray) : Prop :=
  (transferFromValueWord cd).toNat ≤
    (transferFromCurrentAllowanceOf (ownStorage evm) evm.message.caller cd).toNat

abbrev transferFromBalanceEnough (evm : Evm fork Meter) (cd : ByteArray) : Prop :=
  (transferFromValueWord cd).toNat ≤ (transferFromFromBalanceOf (ownStorage evm) cd).toNat

/-- The `from` balance re-read after the allowance debit covers the value (it differs from the
checked balance only when the two slots coincide). -/
abbrev transferFromDebitEnough (evm : Evm fork Meter) (cd : ByteArray) : Prop :=
  (transferFromValueWord cd).toNat ≤ (transferFromFromBalanceOf
    (transferFromAllowanceSlots (ownStorage evm) evm.message.caller cd) cd).toNat

abbrev transferFromFits (evm : Evm fork Meter) (cd : ByteArray) : Prop :=
  transferFromNewToNatOf (ownStorage evm) evm.message.caller cd < 2 ^ 256

/-- The common prefix: the callvalue check, the allowance read and both checks. -/
theorem transferFromBody_prefix (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0) (hallow : transferFromAllowanceEnough evm cd)
    (hbal : transferFromBalanceEnough evm cd) {rest : List Stmt} {res}
    (h : ExecBlock fork erc20Config
      (transferFromF2 (transferFromCurrentAllowanceOf (ownStorage evm) evm.message.caller cd) cd
        imms) evm rest res) :
    ExecBlock fork erc20Config (transferFromF cd imms) evm
      (.require (.binary .eq (.env .callvalue) (.intLit 0)) ::
        .letDecl "currentAllowance" (some uint256) (.storage (allowanceRef (.var "from") sender)) ::
        .require (.binary .ge (.var "currentAllowance") (.var "value")) ::
        .require (.binary .ge (.storage (balanceOfRef (.var "from"))) (.var "value")) :: rest)
      res :=
  ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transferFrom_currentAllowance evm cd)) <|
    ExecBlock.consNormal (ExecStmt.requireTrue (by
      rw [evalExpr_transferFrom_require_allowance, decide_eq_true hallow])) <|
    ExecBlock.consNormal (ExecStmt.requireTrue (by
      rw [evalExpr_transferFrom_require_from, decide_eq_true hbal])) h

theorem erc20TransferFromBodyReturns (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0) (hallow : transferFromAllowanceEnough evm cd)
    (hbal : transferFromBalanceEnough evm cd) (hdebit : transferFromDebitEnough evm cd)
    (hfit : transferFromFits evm cd) (hs : evm.message.isStatic = false) :
    ExecTransitionBody fork erc20Config erc20Contract evm (transferFromStore cd)
      transferFromTransition.body
      (.returned (transferFromF2
          (transferFromCurrentAllowanceOf (ownStorage evm) evm.message.caller cd) cd imms)
        (transferFromAfterCredit evm cd) (some [(.bool true)])) imms :=
  ExecFuncBody.execBlockRet <| transferFromBody_prefix evm cd hwv hallow hbal <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs)
      (evalExpr_transferFrom_allowance_debit _ cd evm hallow)
      (transferFromAssignAllowance evm cd)) <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs)
      (evalExpr_transferFrom_balance_debit _ cd _ (by
        unfold transferFromFromBalanceOf
        rw [ownStorage_transferFromAfterAllowance_load]; exact hdebit))
      (transferFromAssignFrom _ evm cd)) <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs)
      (checkedAddSourceOk (evalExpr_transferFrom_to_balance _ cd _)
        (evalExpr_transferFrom_value _ cd _)
        (by rw [ownStorage_transferFromAfterDebit_load]; exact hfit))
      (transferFromAssignTo _ evm cd)) <|
    ExecBlock.consNormal (ExecStmt.emit (by exact hs) (evalExprs_transferFrom_event _ _ cd)) <|
    ExecBlock.consReturn (ExecStmt.return (by simp [evalExprs?, evalExpr?, EvalResult.bind, bind,
      pure]))

/-- Static mode: the body halts at its first storage write (the allowance debit). -/
theorem erc20TransferFromBodyStatic (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0) (hallow : transferFromAllowanceEnough evm cd)
    (hbal : transferFromBalanceEnough evm cd) (hs : evm.message.isStatic = true) :
    ExecTransitionBody fork erc20Config erc20Contract evm (transferFromStore cd)
      transferFromTransition.body .staticViolation imms :=
  ExecFuncBody.execBlockStatic <| transferFromBody_prefix evm cd hwv hallow hbal <|
    ExecBlock.consStatic (ExecStmt.assignStatic
      (evalExpr_transferFrom_allowance_debit _ cd evm hallow)
      (transferFromAssignAllowance evm cd) hs)

theorem erc20TransferFromBodyReverts_allowance (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0) (hlt : ¬ transferFromAllowanceEnough evm cd) :
    ExecTransitionBody fork erc20Config erc20Contract evm (transferFromStore cd)
      transferFromTransition.body .reverted imms :=
  ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transferFrom_currentAllowance evm cd)) <|
    ExecBlock.consRevert (ExecStmt.requireFalse (by
      rw [evalExpr_transferFrom_require_allowance, decide_eq_false hlt]))

theorem erc20TransferFromBodyReverts_balance (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0) (hallow : transferFromAllowanceEnough evm cd)
    (hlt : ¬ transferFromBalanceEnough evm cd) :
    ExecTransitionBody fork erc20Config erc20Contract evm (transferFromStore cd)
      transferFromTransition.body .reverted imms :=
  ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transferFrom_currentAllowance evm cd)) <|
    ExecBlock.consNormal (ExecStmt.requireTrue (by
      rw [evalExpr_transferFrom_require_allowance, decide_eq_true hallow])) <|
    ExecBlock.consRevert (ExecStmt.requireFalse (by
      rw [evalExpr_transferFrom_require_from, decide_eq_false hlt]))

/-- The re-read `from` balance underflows the checked subtraction. -/
theorem erc20TransferFromBodyReverts_balanceDebit (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0) (hallow : transferFromAllowanceEnough evm cd)
    (hbal : transferFromBalanceEnough evm cd) (hlt : ¬ transferFromDebitEnough evm cd)
    (hs : evm.message.isStatic = false) :
    ExecTransitionBody fork erc20Config erc20Contract evm (transferFromStore cd)
      transferFromTransition.body .reverted imms :=
  ExecFuncBody.execBlockRevert <| transferFromBody_prefix evm cd hwv hallow hbal <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs)
      (evalExpr_transferFrom_allowance_debit _ cd evm hallow)
      (transferFromAssignAllowance evm cd)) <|
    ExecBlock.consRevert (ExecStmt.assignExprRevert
      (evalExpr_transferFrom_balance_debit_revert _ cd _ (by
        unfold transferFromFromBalanceOf
        rw [ownStorage_transferFromAfterAllowance_load]; exact Nat.lt_of_not_le hlt)))

theorem erc20TransferFromBodyReverts_overflow (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0) (hallow : transferFromAllowanceEnough evm cd)
    (hbal : transferFromBalanceEnough evm cd) (hdebit : transferFromDebitEnough evm cd)
    (hover : ¬ transferFromFits evm cd) (hs : evm.message.isStatic = false) :
    ExecTransitionBody fork erc20Config erc20Contract evm (transferFromStore cd)
      transferFromTransition.body .reverted imms :=
  ExecFuncBody.execBlockRevert <| transferFromBody_prefix evm cd hwv hallow hbal <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs)
      (evalExpr_transferFrom_allowance_debit _ cd evm hallow)
      (transferFromAssignAllowance evm cd)) <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs)
      (evalExpr_transferFrom_balance_debit _ cd _ (by
        unfold transferFromFromBalanceOf
        rw [ownStorage_transferFromAfterAllowance_load]; exact hdebit))
      (transferFromAssignFrom _ evm cd)) <|
    ExecBlock.consRevert (ExecStmt.assignExprRevert
      (checkedAddSourceOverflow (evalExpr_transferFrom_to_balance _ cd _)
        (evalExpr_transferFrom_value _ cd _)
        (by rw [ownStorage_transferFromAfterDebit_load]; exact Nat.le_of_not_lt hover)))

end Stele

/-! ## The bytecode runs -/

/-- The allowance slot solc hashes for the caller and a canonical `from` word. -/
theorem transferFromAllowanceKeccakSlot (caller : Address) (cd : ByteArray)
    (hf : (transferFromFromWord cd).toNat < 2 ^ 160) :
    keccak (wordBytes (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) caller.toU256)) ++
      wordBytes (keccak (wordBytes (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (transferFromFromWord cd))) ++
        wordBytes 1))) = transferFromAllowanceSlot caller cd := by
  rw [erc20Mask2 hf, erc20Mask2_caller]
  simp only [transferFromAllowanceSlot, erc20AllowanceSlot, erc20AllowanceOwnerSlot,
    erc20MappingSlot, keyValueToWord, erc20AddrWord hf]

theorem transferFromFromKeccakSlot (cd : ByteArray)
    (hf : (transferFromFromWord cd).toNat < 2 ^ 160) :
    keccak (wordBytes (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (transferFromFromWord cd))) ++ wordBytes 0) =
      transferFromFromSlot cd := by
  rw [erc20Mask2 hf, balanceOfKeccakSlot hf]; rfl

theorem transferFromToKeccakSlot (cd : ByteArray)
    (ht : (transferFromToWord cd).toNat < 2 ^ 160) :
    keccak (wordBytes (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (transferFromToWord cd))) ++ wordBytes 0) =
      transferFromToSlot cd := by
  rw [erc20Mask2 ht, balanceOfKeccakSlot ht]; rfl

theorem erc20TransferFrom_static944 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256} {kb1005 kb1064 : ByteArray} 
    (hstack : R.length + 11 ≤ 1024) 
    (hk1005 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x5))) ((32 : U256) + (0 : U256)) (1 : U256)) 0 kb1005) 
    (hks1005 : kb1005.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat) 
    (hk1064 : Holds (writeWord (writeWord (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x5))) ((32 : U256) + (0 : U256)) (1 : U256)) (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (keccak kb1005)) 0 kb1064) 
    (hks1064 : kb1064.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat) 
    (hs : msg.isStatic = true) 
    (h : RD fork erc20Bytecode msg g e0 944 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)  :
    RDstatic fork msg e0 := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 944) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup8 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 21 rfl
  have r6 := r5.and d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 21 rfl
  have r8 := r7.and d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.dup2 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.mstoreW d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (32 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.add d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.swap1 d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.dup2 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.mstoreW d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (32 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.add d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push0 d17.head (by rd_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.keccakHolds d18.head hk1005 hks1005 rfl
  have d19 := d18.next 1 rfl
  have r20 := r19.push0 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.caller d20.head (by rd_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d21.head d21.data (by rd_ov)
  have d22 := d21.next 21 rfl
  have r23 := r22.and d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d23.head d23.data (by rd_ov)
  have d24 := d23.next 21 rfl
  have r25 := r24.and d24.head
  have d25 := d24.next 1 rfl
  have r26 := r25.dup2 d25.head (by rd_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.mstoreW d26.head
  have d27 := d26.next 1 rfl
  have r28 := r27.push1 (32 : U256) d27.head d27.data (by rd_ov)
  have d28 := d27.next 2 rfl
  have r29 := r28.add d28.head
  have d29 := d28.next 1 rfl
  have r30 := r29.swap1 d29.head
  have d30 := d29.next 1 rfl
  have r31 := r30.dup2 d30.head (by rd_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.mstoreW d31.head
  have d32 := d31.next 1 rfl
  have r33 := r32.push1 (32 : U256) d32.head d32.data (by rd_ov)
  have d33 := d32.next 2 rfl
  have r34 := r33.add d33.head
  have d34 := d33.next 1 rfl
  have r35 := r34.push0 d34.head (by rd_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.keccakHolds d35.head hk1064 hks1064 rfl
  have d36 := d35.next 1 rfl
  have r37 := r36.dup2 d36.head (by rd_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.swap1 d37.head
  have d38 := d37.next 1 rfl
  exact r38.sstoreStatic d38.head hs

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}

/-! The words and states of the run: `A` the allowance, `S1` the state after its debit, `B1` the
re-read `from` balance, `S2` the state after its debit, `B2` the `to` balance read there. -/

abbrev tfA (msg : Message fork) (state : TransactionState) : U256 :=
  state.getStorage msg.currentTarget
    (U256.toBeBytes (transferFromAllowanceSlot msg.caller msg.data))

abbrev tfS1 (msg : Message fork) (state : TransactionState) : TransactionState :=
  sstoreState state msg.currentTarget
    (U256.toBeBytes (transferFromAllowanceSlot msg.caller msg.data))
    (tfA msg state - transferFromValueWord msg.data)

abbrev tfB1 (msg : Message fork) (state : TransactionState) : U256 :=
  (tfS1 msg state).getStorage msg.currentTarget (U256.toBeBytes (transferFromFromSlot msg.data))

abbrev tfS2 (msg : Message fork) (state : TransactionState) : TransactionState :=
  sstoreState (tfS1 msg state) msg.currentTarget (U256.toBeBytes (transferFromFromSlot msg.data))
    (tfB1 msg state - transferFromValueWord msg.data)

abbrev tfB2 (msg : Message fork) (state : TransactionState) : U256 :=
  (tfS2 msg state).getStorage msg.currentTarget (U256.toBeBytes (transferFromToSlot msg.data))

abbrev tfS3 (msg : Message fork) (state : TransactionState) : TransactionState :=
  sstoreState (tfS2 msg state) msg.currentTarget (U256.toBeBytes (transferFromToSlot msg.data))
    (tfB2 msg state + transferFromValueWord msg.data)

/-- The tail of the stack the body works on. -/
abbrev tfTail (msg : Message fork) : List U256 :=
  [transferFromValueWord msg.data, transferFromToWord msg.data, transferFromFromWord msg.data, 204,
    solcSelectorWord msg]

/-! The run's words, read on the entry frame. -/

theorem tfLoad0 (k : U256) :
    state.getStorage msg.currentTarget (U256.toBeBytes k) =
      (ownStorage (startFrame msg state substate g)).load k :=
  loadEquiv (E := startFrame msg state substate g) (EVM.StateEquiv.refl _) k

theorem tfA_eq :
    tfA msg state = transferFromCurrentAllowanceOf (ownStorage (startFrame msg state substate g))
      msg.caller msg.data :=
  tfLoad0 (substate := substate) (g := g) _

theorem tfS1_equiv : EVM.StateEquiv (tfS1 msg state)
    (transferFromAfterAllowance (startFrame msg state substate g) msg.data).state := by
  dsimp only [tfS1]
  rw [tfA_eq (substate := substate) (g := g)]
  exact storeEquiv (E := startFrame msg state substate g) (EVM.StateEquiv.refl _) _ _

theorem tfB1_eq :
    tfB1 msg state = transferFromFromBalanceOf (transferFromAllowanceSlots
      (ownStorage (startFrame msg state substate g)) msg.caller msg.data) msg.data :=
  (loadEquiv (E := transferFromAfterAllowance (startFrame msg state substate g) msg.data)
    tfS1_equiv _).trans (ownStorage_transferFromAfterAllowance_load _ _ _)

theorem tfS2_equiv : EVM.StateEquiv (tfS2 msg state)
    (transferFromAfterDebit (startFrame msg state substate g) msg.data).state := by
  have e : tfB1 msg state = (ownStorage (transferFromAfterAllowance
      (startFrame msg state substate g) msg.data)).load (transferFromFromSlot msg.data) :=
    loadEquiv (E := transferFromAfterAllowance (startFrame msg state substate g) msg.data)
      tfS1_equiv _
  dsimp only [tfS2]
  rw [e]
  exact storeEquiv (E := transferFromAfterAllowance (startFrame msg state substate g) msg.data)
    (tfS1_equiv (substate := substate) (g := g)) _ _

theorem tfB2_eq :
    tfB2 msg state = transferFromToBalanceOf (ownStorage (startFrame msg state substate g))
      msg.caller msg.data :=
  (loadEquiv (E := transferFromAfterDebit (startFrame msg state substate g) msg.data)
    tfS2_equiv _).trans (ownStorage_transferFromAfterDebit_load _ _ _)

theorem tfS3_equiv : EVM.StateEquiv (tfS3 msg state)
    (transferFromAfterCredit (startFrame msg state substate g) msg.data).state := by
  have e : tfB2 msg state = (ownStorage (transferFromAfterDebit
      (startFrame msg state substate g) msg.data)).load (transferFromToSlot msg.data) :=
    loadEquiv (E := transferFromAfterDebit (startFrame msg state substate g) msg.data)
      tfS2_equiv _
  dsimp only [tfS3]
  rw [e]
  exact storeEquiv (E := transferFromAfterDebit (startFrame msg state substate g) msg.data)
    (tfS2_equiv (substate := substate) (g := g)) _ _

include hF

theorem erc20TransferFromX_toDecoder (hreach : AtEntry fork msg state substate g 178) :
    ∃ C, RD fork erc20Bytecode msg g (startFrame msg state substate g) 2098
      (4 :: erc20CalldataEnd msg :: 199 :: 204 :: [solcSelectorWord msg]) solcFreePtrMem .empty
      state C :=
  let ⟨_, h⟩ := hreach
  ⟨_, erc20_block_178 hF (by rd_ov) h⟩

/-- Decoded arguments: at the body (pc 613). -/
theorem erc20TransferFromX_decoded (hsz100 : 100 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hf : (transferFromFromWord msg.data).toNat < 2 ^ 160)
    (ht : (transferFromToWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 178) :
    ∃ C, RD fork erc20Bytecode msg g (startFrame msg state substate g) 613 (tfTail msg)
      solcFreePtrMem .empty state C := by
  obtain ⟨_, h⟩ := erc20TransferFromX_toDecoder hF hreach
  obtain ⟨_, h199⟩ := erc20DecAddrAddrUintOk hF h
    (erc20LenCheckOk msg (n := 3) hsz100 hbig hsize) hf ht (by jump_dest) (by simp)
  exact ⟨_, erc20_block_199 hF (by rd_ov) h199⟩

/-- Past the allowance check (pc 805). -/
theorem erc20TransferFromX_afterAllowance (hsz100 : 100 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hf : (transferFromFromWord msg.data).toNat < 2 ^ 160)
    (ht : (transferFromToWord msg.data).toNat < 2 ^ 160)
    (hallow : (transferFromValueWord msg.data).toNat ≤ (tfA msg state).toNat)
    (hreach : AtEntry fork msg state substate g 178) :
    ∃ C mem, MemOk mem ∧ RD fork erc20Bytecode msg g (startFrame msg state substate g) 805
      (tfA msg state :: 0 :: tfTail msg) mem .empty state C := by
  obtain ⟨_, h⟩ := erc20TransferFromX_decoded hF hsz100 hbig hsize hf ht hreach
  have m0 := memOk_solcFreePtrMem
  have m1 := m0.hash (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (transferFromFromWord msg.data))) 1
  obtain ⟨_, -, h805⟩ := erc20_block_613_taken hF (by rd_ov) (erc20HashHolds m0.1 _ _)
    (erc20HashSize _ _) (erc20HashHolds m1.1 _ _) (erc20HashSize _ _)
    (by rw [transferFromAllowanceKeccakSlot _ _ hf, ult_zero hallow, isZero_zero]; decide) h
  simp only [erc20_block_613_taken_stack, transferFromAllowanceKeccakSlot _ _ hf] at h805
  exact ⟨_, _, m1.hash _ _, h805⟩

/-- The allowance check fails: `Error("ERC20: insufficient allowance")`. -/
theorem erc20TransferFromX_insufficientAllowance (hsz100 : 100 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hf : (transferFromFromWord msg.data).toNat < 2 ^ 160)
    (ht : (transferFromToWord msg.data).toNat < 2 ^ 160)
    (hlt : (tfA msg state).toNat < (transferFromValueWord msg.data).toNat)
    (hreach : AtEntry fork msg state substate g 178) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := erc20TransferFromX_decoded hF hsz100 hbig hsize hf ht hreach
  have m0 := memOk_solcFreePtrMem
  have m1 := m0.hash (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (transferFromFromWord msg.data))) 1
  obtain ⟨_, -, h747⟩ := erc20_block_613_fallthrough hF (by rd_ov) (erc20HashHolds m0.1 _ _)
    (erc20HashSize _ _) (erc20HashHolds m1.1 _ _) (erc20HashSize _ _)
    (by rw [transferFromAllowanceKeccakSlot _ _ hf, ult_one hlt]; decide) h
  exact erc20AllowanceError747 hF (m1.hash _ _) h747 (by simp)

/-- Past both checks and the allowance's checked `-`: at its `SSTORE` (pc 944). -/
theorem erc20TransferFromX_at944 (hsz100 : 100 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hf : (transferFromFromWord msg.data).toNat < 2 ^ 160)
    (ht : (transferFromToWord msg.data).toNat < 2 ^ 160)
    (hallow : (transferFromValueWord msg.data).toNat ≤ (tfA msg state).toNat)
    (hbal : (transferFromValueWord msg.data).toNat ≤ (state.getStorage msg.currentTarget
      (U256.toBeBytes (transferFromFromSlot msg.data))).toNat)
    (hreach : AtEntry fork msg state substate g 178) :
    ∃ C mem, MemOk mem ∧ RD fork erc20Bytecode msg g (startFrame msg state substate g) 944
      ((tfA msg state - transferFromValueWord msg.data) :: tfA msg state :: 0 :: tfTail msg) mem
      .empty state C := by
  obtain ⟨_, _, m, h⟩ := erc20TransferFromX_afterAllowance hF hsz100 hbig hsize hf ht hallow hreach
  obtain ⟨_, -, h932⟩ := erc20_block_805_taken hF (by rd_ov) (erc20HashHolds m.1 _ _)
    (erc20HashSize _ _)
    (by rw [transferFromFromKeccakSlot _ hf, ult_zero hbal, isZero_zero]; decide) h
  obtain ⟨_, h944⟩ := erc20CheckedSub hF (erc20_block_932 hF (by rd_ov) h932) hallow
    (by jump_dest) (by simp)
  exact ⟨_, _, m.hash _ _, h944⟩

/-- The balance check fails: `Error("ERC20: insufficient balance")`. -/
theorem erc20TransferFromX_insufficientBalance (hsz100 : 100 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hf : (transferFromFromWord msg.data).toNat < 2 ^ 160)
    (ht : (transferFromToWord msg.data).toNat < 2 ^ 160)
    (hallow : (transferFromValueWord msg.data).toNat ≤ (tfA msg state).toNat)
    (hlt : (state.getStorage msg.currentTarget
      (U256.toBeBytes (transferFromFromSlot msg.data))).toNat <
        (transferFromValueWord msg.data).toNat)
    (hreach : AtEntry fork msg state substate g 178) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, _, m, h⟩ := erc20TransferFromX_afterAllowance hF hsz100 hbig hsize hf ht hallow hreach
  obtain ⟨_, -, h874⟩ := erc20_block_805_fallthrough hF (by rd_ov) (erc20HashHolds m.1 _ _)
    (erc20HashSize _ _) (by rw [transferFromFromKeccakSlot _ hf, ult_one hlt]; decide) h
  exact erc20BalanceError874 hF (m.hash _ _) h874 (by simp)

/-- Static: the allowance `SSTORE` halts. -/
theorem erc20TransferFromX_static (hsz100 : 100 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hf : (transferFromFromWord msg.data).toNat < 2 ^ 160)
    (ht : (transferFromToWord msg.data).toNat < 2 ^ 160)
    (hallow : (transferFromValueWord msg.data).toNat ≤ (tfA msg state).toNat)
    (hbal : (transferFromValueWord msg.data).toNat ≤ (state.getStorage msg.currentTarget
      (U256.toBeBytes (transferFromFromSlot msg.data))).toNat)
    (hs : msg.isStatic = true) (hreach : AtEntry fork msg state substate g 178) :
    RDstatic fork msg (startFrame msg state substate g) := by
  obtain ⟨_, _, m, h⟩ := erc20TransferFromX_at944 hF hsz100 hbig hsize hf ht hallow hbal hreach
  exact erc20TransferFrom_static944 hF (by rd_ov) (erc20HashHolds m.1 _ _) (erc20HashSize _ _)
    (erc20HashHolds (m.hash _ _).1 _ _) (erc20HashSize _ _) hs h

/-- Non-static: the allowance `SSTORE`, then the re-read `from` balance at its checked `-`. -/
theorem erc20TransferFromX_afterAllowanceStore (hsz100 : 100 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hf : (transferFromFromWord msg.data).toNat < 2 ^ 160)
    (ht : (transferFromToWord msg.data).toNat < 2 ^ 160)
    (hallow : (transferFromValueWord msg.data).toNat ≤ (tfA msg state).toNat)
    (hbal : (transferFromValueWord msg.data).toNat ≤ (state.getStorage msg.currentTarget
      (U256.toBeBytes (transferFromFromSlot msg.data))).toNat)
    (hs : msg.isStatic = false) (hreach : AtEntry fork msg state substate g 178) :
    ∃ C mem, MemOk mem ∧ RD fork erc20Bytecode msg g (startFrame msg state substate g) 2552
      (tfB1 msg state :: transferFromValueWord msg.data :: 1143 :: 0 ::
        transferFromFromSlot msg.data :: transferFromValueWord msg.data :: tfA msg state :: 0 ::
        tfTail msg) mem .empty (tfS1 msg state) C := by
  obtain ⟨_, _, m, h⟩ := erc20TransferFromX_at944 hF hsz100 hbig hsize hf ht hallow hbal hreach
  have m1 := (m.hash (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (transferFromFromWord msg.data))) 1).hash
    (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))
    (keccak (wordBytes (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (transferFromFromWord msg.data))) ++
      wordBytes 1))
  obtain ⟨_, -, h1137⟩ := erc20_block_944 hF (by rd_ov) (erc20HashHolds m.1 _ _)
    (erc20HashSize _ _) (erc20HashHolds (m.hash _ _).1 _ _) (erc20HashSize _ _) hs
    (erc20HashHolds m1.1 _ _) (erc20HashSize _ _) h
  have h2552 := erc20_block_1137 hF (by rd_ov) h1137
  simp only [erc20_block_1137_stack, transferFromAllowanceKeccakSlot _ _ hf,
    transferFromFromKeccakSlot _ hf] at h2552
  exact ⟨_, _, m1.hash _ _, h2552⟩

/-- The re-read `from` balance underflows the checked `-`. -/
theorem erc20TransferFromX_balanceDebitUnderflow (hsz100 : 100 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hf : (transferFromFromWord msg.data).toNat < 2 ^ 160)
    (ht : (transferFromToWord msg.data).toNat < 2 ^ 160)
    (hallow : (transferFromValueWord msg.data).toNat ≤ (tfA msg state).toNat)
    (hbal : (transferFromValueWord msg.data).toNat ≤ (state.getStorage msg.currentTarget
      (U256.toBeBytes (transferFromFromSlot msg.data))).toNat)
    (hlt : (tfB1 msg state).toNat < (transferFromValueWord msg.data).toNat)
    (hs : msg.isStatic = false) (hreach : AtEntry fork msg state substate g 178) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, _, _, h⟩ :=
    erc20TransferFromX_afterAllowanceStore hF hsz100 hbig hsize hf ht hallow hbal hs hreach
  exact erc20CheckedSubRevert hF h hlt (by simp)

/-- Non-static: both debits; at the `to` credit's checked `+` (pc 2603). -/
theorem erc20TransferFromX_afterFromStore (hsz100 : 100 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hf : (transferFromFromWord msg.data).toNat < 2 ^ 160)
    (ht : (transferFromToWord msg.data).toNat < 2 ^ 160)
    (hallow : (transferFromValueWord msg.data).toNat ≤ (tfA msg state).toNat)
    (hbal : (transferFromValueWord msg.data).toNat ≤ (state.getStorage msg.currentTarget
      (U256.toBeBytes (transferFromFromSlot msg.data))).toNat)
    (hdebit : (transferFromValueWord msg.data).toNat ≤ (tfB1 msg state).toNat)
    (hs : msg.isStatic = false) (hreach : AtEntry fork msg state substate g 178) :
    ∃ C mem, MemOk mem ∧ RD fork erc20Bytecode msg g (startFrame msg state substate g) 2603
      (tfB2 msg state :: transferFromValueWord msg.data :: 1225 :: 0 ::
        transferFromToSlot msg.data :: transferFromValueWord msg.data :: tfA msg state :: 0 ::
        tfTail msg) mem .empty (tfS2 msg state) C := by
  obtain ⟨_, _, m, h⟩ :=
    erc20TransferFromX_afterAllowanceStore hF hsz100 hbig hsize hf ht hallow hbal hs hreach
  obtain ⟨_, h1143⟩ := erc20CheckedSub hF h hdebit (by jump_dest) (by simp)
  obtain ⟨_, -, h2603⟩ := erc20_block_1143 hF (by rd_ov) hs (erc20HashHolds m.1 _ _)
    (erc20HashSize _ _) h1143
  simp only [erc20_block_1143_stack, transferFromToKeccakSlot _ ht] at h2603
  exact ⟨_, _, m.hash _ _, h2603⟩

/-- Non-static, the `to` credit overflows: the checked `+` panics. -/
theorem erc20TransferFromX_overflow (hsz100 : 100 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hf : (transferFromFromWord msg.data).toNat < 2 ^ 160)
    (ht : (transferFromToWord msg.data).toNat < 2 ^ 160)
    (hallow : (transferFromValueWord msg.data).toNat ≤ (tfA msg state).toNat)
    (hbal : (transferFromValueWord msg.data).toNat ≤ (state.getStorage msg.currentTarget
      (U256.toBeBytes (transferFromFromSlot msg.data))).toNat)
    (hdebit : (transferFromValueWord msg.data).toNat ≤ (tfB1 msg state).toNat)
    (hover : 2 ^ 256 ≤ (tfB2 msg state).toNat + (transferFromValueWord msg.data).toNat)
    (hs : msg.isStatic = false) (hreach : AtEntry fork msg state substate g 178) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, _, _, h⟩ :=
    erc20TransferFromX_afterFromStore hF hsz100 hbig hsize hf ht hallow hbal hdebit hs hreach
  exact erc20CheckedAddRevert hF h hover (by simp)

/-- Non-static, no failure: three `SSTORE`s, the event, and `return true`. -/
theorem erc20X_transferFrom (hsz100 : 100 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hf : (transferFromFromWord msg.data).toNat < 2 ^ 160)
    (ht : (transferFromToWord msg.data).toNat < 2 ^ 160)
    (hallow : (transferFromValueWord msg.data).toNat ≤ (tfA msg state).toNat)
    (hbal : (transferFromValueWord msg.data).toNat ≤ (state.getStorage msg.currentTarget
      (U256.toBeBytes (transferFromFromSlot msg.data))).toNat)
    (hdebit : (transferFromValueWord msg.data).toNat ≤ (tfB1 msg state).toNat)
    (hfit : (tfB2 msg state).toNat + (transferFromValueWord msg.data).toNat < 2 ^ 256)
    (hs : msg.isStatic = false) (hreach : AtEntry fork msg state substate g 178) :
    RDret fork msg (startFrame msg state substate g) (tfS3 msg state) (wordBytes 1) := by
  obtain ⟨_, _, m, h⟩ :=
    erc20TransferFromX_afterFromStore hF hsz100 hbig hsize hf ht hallow hbal hdebit hs hreach
  obtain ⟨_, h1225⟩ := erc20CheckedAdd hF h hfit (by jump_dest) (by simp)
  obtain ⟨_, -, h2073⟩ := erc20_block_1225 hF (by rd_ov) hs m.2 h1225
  obtain ⟨_, h1325⟩ := erc20EncodeUint hF h2073 (by jump_dest) (by simp)
  have m2 := m.writeWord (a := (128 : U256) + 0) (transferFromValueWord msg.data) (by decide)
  have h204 := erc20_block_1325 hF (by rd_ov) m2.2 hs (by jump_dest) h1325
  have hr := erc20ReturnBool204 hF (m2.grow _) h204 (by simp)
  rw [show isZero (isZero (1 : U256)) = 1 by decide] at hr
  exact hr

theorem erc20TransferFromX_shortarg (hsz4 : 4 ≤ msg.data.size) (hshort : msg.data.size < 100)
    (hsize : msg.data.size < 2 ^ 256) (hreach : AtEntry fork msg state substate g 178) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := erc20TransferFromX_toDecoder hF hreach
  erc20DecAddrAddrUintShort hF h (erc20LenCheckShort msg (n := 3) hsz4 hshort hsize (by decide))
    (by simp)

theorem erc20TransferFromX_hugearg (hbig : 2 ^ 255 + 4 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hreach : AtEntry fork msg state substate g 178) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := erc20TransferFromX_toDecoder hF hreach
  erc20DecAddrAddrUintShort hF h (erc20LenCheckHuge msg (n := 3) hbig hsize (by decide)) (by simp)

theorem erc20TransferFromX_noncanon_from (hsz100 : 100 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hnc : ¬ (transferFromFromWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 178) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := erc20TransferFromX_toDecoder hF hreach
  erc20DecAddrAddrUintNoncanon0 hF h (erc20LenCheckOk msg (n := 3) hsz100 hbig hsize) hnc (by simp)

theorem erc20TransferFromX_noncanon_to (hsz100 : 100 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hf : (transferFromFromWord msg.data).toNat < 2 ^ 160)
    (hnc : ¬ (transferFromToWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 178) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := erc20TransferFromX_toDecoder hF hreach
  erc20DecAddrAddrUintNoncanon1 hF h (erc20LenCheckOk msg (n := 3) hsz100 hbig hsize) hf hnc
    (by simp)

end Runs

/-! ## Refinement -/

theorem erc20TransferFromSelector_size {msg : Message fork} (hsel : selIs msg transferFromSel) :
    4 ≤ msg.data.size :=
  selIs_size rfl hsel

theorem erc20Dispatch_transferFrom {cd : ByteArray}
    (hsel : (transferFromSel == cd.extract 0 4) = true) :
    dispatchMsg erc20Contract cd = some transferFromTransition := by
  have hcd : cd.extract 0 4 = transferFromSel := (byteArray_eq_of_beq hsel).symm
  rw [erc20Dispatch_eq, hcd]; decide +kernel

/-- `transferFrom(address,address,uint256)` refines its transition. -/
theorem erc20TransferFromBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} (hcode : msg.code = erc20Bytecode)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg transferFromSel) :
    runtimeRefinementFor fork erc20Config erc20Contract msg state substate g held := by
  have hreach := erc20ReachTransferFrom hF (state := state) (substate := substate) hcode held hwv
    hsize hsel
  have hsz4 := erc20TransferFromSelector_size hsel
  have hd := erc20Dispatch_transferFrom hsel
  have eA := tfA_eq (msg := msg) (state := state) (substate := substate) (g := g)
  have eB := tfLoad0 (msg := msg) (state := state) (substate := substate) (g := g)
    (transferFromFromSlot msg.data)
  have eB1 := tfB1_eq (msg := msg) (state := state) (substate := substate) (g := g)
  have eB2 := tfB2_eq (msg := msg) (state := state) (substate := substate) (g := g)
  by_cases hsz100 : 100 ≤ msg.data.size
  · by_cases hbig : msg.data.size < 2 ^ 255 + 4
    · by_cases hf : (transferFromFromWord msg.data).toNat < 2 ^ 160
      · by_cases ht : (transferFromToWord msg.data).toNat < 2 ^ 160
        · have hdec := erc20Decode_transferFrom_ok hsz100 hbig hf ht
          by_cases hallow : transferFromAllowanceEnough (startFrame msg state substate g) msg.data
          · have hallow' : (transferFromValueWord msg.data).toNat ≤ (tfA msg state).toNat := by
              rw [eA]; exact hallow
            by_cases hbal : transferFromBalanceEnough (startFrame msg state substate g) msg.data
            · have hbal' : (transferFromValueWord msg.data).toNat ≤ (state.getStorage
                  msg.currentTarget (U256.toBeBytes (transferFromFromSlot msg.data))).toNat := by
                rw [eB]; exact hbal
              cases hs : msg.isStatic
              · by_cases hdebit :
                    transferFromDebitEnough (startFrame msg state substate g) msg.data
                · have hdebit' : (transferFromValueWord msg.data).toNat ≤ (tfB1 msg state).toNat := by
                    rw [eB1]; exact hdebit
                  by_cases hfit : transferFromFits (startFrame msg state substate g) msg.data
                  · have hfit' : (tfB2 msg state).toNat + (transferFromValueWord msg.data).toNat <
                        2 ^ 256 := by
                      rw [eB2]; exact hfit
                    exact (erc20X_transferFrom hF hsz100 hbig hsize hf ht hallow' hbal' hdebit'
                      hfit' hs hreach).reEquivExecutionGen hd hdec
                      (erc20TransferFromBodyReturns (imms := ∅) _ msg.data hwv hallow hbal hdebit
                        hfit hs) tfS3_equiv
                      (returnEquiv_of_encode boolTrueReturnEncoding)
                  · have hover' : 2 ^ 256 ≤ (tfB2 msg state).toNat +
                        (transferFromValueWord msg.data).toNat := by
                      rw [eB2]; exact Nat.le_of_not_lt hfit
                    exact (erc20TransferFromX_overflow hF hsz100 hbig hsize hf ht hallow' hbal'
                      hdebit' hover' hs hreach).reEquivExecutionRevert hd hdec
                      (erc20TransferFromBodyReverts_overflow _ msg.data hwv hallow hbal hdebit hfit
                        hs)
                · have hlt' : (tfB1 msg state).toNat < (transferFromValueWord msg.data).toNat := by
                    rw [eB1]; exact Nat.lt_of_not_le hdebit
                  exact (erc20TransferFromX_balanceDebitUnderflow hF hsz100 hbig hsize hf ht
                    hallow' hbal' hlt' hs hreach).reEquivExecutionRevert hd hdec
                    (erc20TransferFromBodyReverts_balanceDebit _ msg.data hwv hallow hbal hdebit hs)
              · exact (erc20TransferFromX_static hF hsz100 hbig hsize hf ht hallow' hbal' hs
                  hreach).reEquivStaticHalt hd hdec
                  (erc20TransferFromBodyStatic _ msg.data hwv hallow hbal hs)
            · have hlt' : (state.getStorage msg.currentTarget
                  (U256.toBeBytes (transferFromFromSlot msg.data))).toNat <
                    (transferFromValueWord msg.data).toNat := by
                rw [eB]; exact Nat.lt_of_not_le hbal
              exact (erc20TransferFromX_insufficientBalance hF hsz100 hbig hsize hf ht hallow' hlt'
                hreach).reEquivExecutionRevert hd hdec
                (erc20TransferFromBodyReverts_balance _ msg.data hwv hallow hbal)
          · have hlt' : (tfA msg state).toNat < (transferFromValueWord msg.data).toNat := by
              rw [eA]; exact Nat.lt_of_not_le hallow
            exact (erc20TransferFromX_insufficientAllowance hF hsz100 hbig hsize hf ht hlt'
              hreach).reEquivExecutionRevert hd hdec
              (erc20TransferFromBodyReverts_allowance _ msg.data hwv hallow)
        · exact (erc20TransferFromX_noncanon_to hF hsz100 hbig hsize hf ht
            hreach).reEquivDecodingFailed hd (erc20Decode_transferFrom_none_noncanon_to hsz100 hbig
              hf ht)
      · exact (erc20TransferFromX_noncanon_from hF hsz100 hbig hsize hf
          hreach).reEquivDecodingFailed hd (erc20Decode_transferFrom_none_noncanon_from hsz100 hbig
            hf)
    · exact (erc20TransferFromX_hugearg hF (by omega) hsize hreach).reEquivDecodingFailed hd
        (erc20Decode_transferFrom_none_huge (by omega))
  · exact (erc20TransferFromX_shortarg hF hsz4 (by omega) hsize hreach).reEquivDecodingFailed hd
      (erc20Decode_transferFrom_none_short hsz4 (by omega))

end ERC20
