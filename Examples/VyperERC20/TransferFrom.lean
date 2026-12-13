import Examples.VyperERC20.Common

/-! # Vyper ERC20 — `transferFrom(address,address,uint256)`

The bytecode run is bucket 2 (331) → 343 (call value and call data size) → 353 and 364 (the address
checks of `from` and `to`) → 378 (`SLOAD` of the allowance, the `currentAllowance >= value` check)
→ 423 (`SLOAD` of `from`'s balance, the `fromBalance >= value` check) → 445 (checked `-` of the
allowance) → 461 (`SSTORE` of the allowance, `SLOAD` of `from`'s balance again, checked `-`) → 521
(`SSTORE` of `from`'s balance, `SLOAD` of `to`'s, checked `+`) → 556 (`SSTORE` of `to`'s balance,
`LOG3`, `RETURN`), all generated block summaries.  A failed check, an underflow of the re-read
balance or an overflowing credit reverts at 801.  In a static frame the `SSTORE` of block 461 halts:
the generator emits no static variant, so that block's prefix up to the `SSTORE` is restated here
(`vyperERC20TransferFrom_static461`).

The Stele body runs on the entry frame and writes the executing account's storage map with
`setOwnStorage`; each write is an `SSTORE` up to `EVM.StateEquiv`. -/

namespace VyperERC20

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)
open Examples.VyperERC20.RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-! ## Arguments, slots and words -/

/-- The raw ABI words of the `from`, `to` and `value` arguments. -/
abbrev tfFromWord (cd : ByteArray) : U256 := calldataWord cd 4
abbrev tfToWord (cd : ByteArray) : U256 := calldataWord cd 36
abbrev tfValueWord (cd : ByteArray) : U256 := calldataWord cd 68

abbrev transferFromStore (cd : ByteArray) : Store :=
  (((∅ : Store).insert "from" (.address (toAddressMasked (tfFromWord cd)))).insert "to"
    (.address (toAddressMasked (tfToWord cd)))).insert "value"
    (.int (Int.ofNat (tfValueWord cd).toNat))

/-- The allowance slot of `from` and the caller, and the balance slots of `from` and `to`. -/
abbrev tfAllowSlot (caller : Address) (cd : ByteArray) : U256 :=
  erc20AllowanceSlot (.address (toAddressMasked (tfFromWord cd))) (.address caller)
abbrev tfFromSlot (cd : ByteArray) : U256 :=
  erc20BalanceOfSlot (.address (toAddressMasked (tfFromWord cd)))
abbrev tfToSlot (cd : ByteArray) : U256 :=
  erc20BalanceOfSlot (.address (toAddressMasked (tfToWord cd)))

section Frames

variable {Meter : Type}

abbrev tfAllow (evm : Evm fork Meter) (cd : ByteArray) : U256 :=
  (ownStorage evm).load (tfAllowSlot evm.message.caller cd)

abbrev tfBal (evm : Evm fork Meter) (cd : ByteArray) : U256 :=
  (ownStorage evm).load (tfFromSlot cd)

/-- After `allowance[from][msg.sender] = currentAllowance - value`. -/
abbrev tfE1 (evm : Evm fork Meter) (cd : ByteArray) : Evm fork Meter :=
  setOwnStorage evm ((ownStorage evm).store (tfAllowSlot evm.message.caller cd)
    (tfAllow evm cd - tfValueWord cd))

/-- `from`'s balance, read again after the allowance write. -/
abbrev tfBal1 (evm : Evm fork Meter) (cd : ByteArray) : U256 :=
  (ownStorage (tfE1 evm cd)).load (tfFromSlot cd)

/-- After `balanceOf[from] = balanceOf[from] - value`. -/
abbrev tfE2 (evm : Evm fork Meter) (cd : ByteArray) : Evm fork Meter :=
  setOwnStorage (tfE1 evm cd) ((ownStorage (tfE1 evm cd)).store (tfFromSlot cd)
    (tfBal1 evm cd - tfValueWord cd))

abbrev tfToBal (evm : Evm fork Meter) (cd : ByteArray) : U256 :=
  (ownStorage (tfE2 evm cd)).load (tfToSlot cd)

/-- After `balanceOf[to] = newToBalance`. -/
abbrev tfE3 (evm : Evm fork Meter) (cd : ByteArray) : Evm fork Meter :=
  setOwnStorage (tfE2 evm cd) ((ownStorage (tfE2 evm cd)).store (tfToSlot cd)
    (tfToBal evm cd + tfValueWord cd))

abbrev tfAllowOk (evm : Evm fork Meter) (cd : ByteArray) : Prop :=
  (tfValueWord cd).toNat ≤ (tfAllow evm cd).toNat
abbrev tfBalOk (evm : Evm fork Meter) (cd : ByteArray) : Prop :=
  (tfValueWord cd).toNat ≤ (tfBal evm cd).toNat
abbrev tfBal1Ok (evm : Evm fork Meter) (cd : ByteArray) : Prop :=
  (tfValueWord cd).toNat ≤ (tfBal1 evm cd).toNat
abbrev tfFits (evm : Evm fork Meter) (cd : ByteArray) : Prop :=
  (tfToBal evm cd).toNat + (tfValueWord cd).toNat < 2 ^ 256

end Frames

/-! ## ABI decoding -/

theorem vyperERC20Decode_transferFrom_ok {cd : ByteArray} (hsz : 100 ≤ cd.size)
    (hc0 : (tfFromWord cd).toNat < 2 ^ 160) (hc1 : (tfToWord cd).toNat < 2 ^ 160) :
    vyperERC20Config.externalABI.decodeCalldata? (transferFromTransition.params.map Param.name)
      (transitionSignature transferFromTransition).paramTypes cd =
        some (transferFromStore cd) := by
  show decodeCalldataWithMode .vyper ["from", "to", "value"]
    [.elem .address, .elem .address, abiUInt256] cd = _
  rw [decodeCalldataWithMode_vyper_address_address_uint256_ok hsz hc0 hc1,
    toBE_twenty_eq_toAddressMasked, toBE_twenty_eq_toAddressMasked]

theorem vyperERC20Decode_transferFrom_short {cd : ByteArray} (hsz4 : 4 ≤ cd.size)
    (hsz : cd.size < 100) :
    vyperERC20Config.externalABI.decodeCalldata? (transferFromTransition.params.map Param.name)
      (transitionSignature transferFromTransition).paramTypes cd = none :=
  decodeCalldataWithMode_vyper_address_address_uint256_none_short hsz4 hsz

theorem vyperERC20Decode_transferFrom_noncanon0 {cd : ByteArray} (hsz : 100 ≤ cd.size)
    (hnc : ¬ (tfFromWord cd).toNat < 2 ^ 160) :
    vyperERC20Config.externalABI.decodeCalldata? (transferFromTransition.params.map Param.name)
      (transitionSignature transferFromTransition).paramTypes cd = none :=
  decodeCalldataWithMode_vyper_address_address_uint256_none_noncanon0 hsz hnc

theorem vyperERC20Decode_transferFrom_noncanon1 {cd : ByteArray} (hsz : 100 ≤ cd.size)
    (hc0 : (tfFromWord cd).toNat < 2 ^ 160) (hnc : ¬ (tfToWord cd).toNat < 2 ^ 160) :
    vyperERC20Config.externalABI.decodeCalldata? (transferFromTransition.params.map Param.name)
      (transitionSignature transferFromTransition).paramTypes cd = none :=
  decodeCalldataWithMode_vyper_address_address_uint256_none_noncanon1 hsz hc0 hnc

/-! ## The Stele body -/

section Stele

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {imms : Store}

/-- The frames of the body: the arguments, then `currentAllowance`, `fromBalance`, `toBalance`,
    `newToBalance`. -/
abbrev tfF0 (cd : ByteArray) (imms : Store) : Frame :=
  { contract := erc20Contract, locals := transferFromStore cd, immutables := imms }

abbrev tfF1 (evm : Evm fork Meter) (cd : ByteArray) (imms : Store) : Frame :=
  { tfF0 cd imms with
    locals := (transferFromStore cd).insert "currentAllowance"
      (.int (Int.ofNat (tfAllow evm cd).toNat)) }

abbrev tfF2 (evm : Evm fork Meter) (cd : ByteArray) (imms : Store) : Frame :=
  { tfF1 evm cd imms with
    locals := (tfF1 evm cd imms).locals.insert "fromBalance" (.int (Int.ofNat (tfBal evm cd).toNat)) }

abbrev tfF3 (evm : Evm fork Meter) (cd : ByteArray) (imms : Store) : Frame :=
  { tfF2 evm cd imms with
    locals := (tfF2 evm cd imms).locals.insert "toBalance"
      (.int (Int.ofNat (tfToBal evm cd).toNat)) }

abbrev tfF4 (evm : Evm fork Meter) (cd : ByteArray) (imms : Store) : Frame :=
  { tfF3 evm cd imms with
    locals := (tfF3 evm cd imms).locals.insert "newToBalance"
      (.int (Int.ofNat (tfToBal evm cd + tfValueWord cd).toNat)) }

theorem tf_currentAllowance (evm : Evm fork Meter) (cd : ByteArray) :
    evalExpr? vyperERC20Config (tfF0 cd imms) evm (.storage (allowanceRef (.var "from") sender)) =
      .ok (.int (Int.ofNat (tfAllow evm cd).toNat)) :=
  evalExpr_allowance rfl (by simp)
    (by simp [evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert]) (evalExpr_sender evm)

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem tf_require_allowance (evm : Evm fork Meter) (cd : ByteArray) :
    evalExpr? vyperERC20Config (tfF1 evm cd imms) evm
        (.binary .ge (.var "currentAllowance") (.var "value")) =
      .ok (.bool (decide (tfAllowOk evm cd))) := by
  simp [evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert, EvalResult.bind, bind,
    evalBinaryOp?]

theorem tf_fromBalance (evm : Evm fork Meter) (cd : ByteArray) :
    evalExpr? vyperERC20Config (tfF1 evm cd imms) evm (.storage (balanceOfRef (.var "from"))) =
      .ok (.int (Int.ofNat (tfBal evm cd).toNat)) :=
  evalExpr_balanceOf rfl (by simp)
    (by simp [evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert])

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem tf_require_balance (evm : Evm fork Meter) (cd : ByteArray) :
    evalExpr? vyperERC20Config (tfF2 evm cd imms) evm
        (.binary .ge (.var "fromBalance") (.var "value")) =
      .ok (.bool (decide (tfBalOk evm cd))) := by
  simp [evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert, EvalResult.bind, bind,
    evalBinaryOp?]

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem tf_value (evm evm' : Evm fork Meter) (cd : ByteArray) :
    evalExpr? vyperERC20Config (tfF2 evm cd imms) evm' (.var "value") =
      .ok (.int (Int.ofNat (tfValueWord cd).toNat)) := by
  simp [evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert]

theorem tf_debitAllowance (evm : Evm fork Meter) (cd : ByteArray) (hok : tfAllowOk evm cd) :
    evalExpr? vyperERC20Config (tfF2 evm cd imms) evm
        (.binary .sub (.var "currentAllowance") (.var "value")) =
      .ok (.int (Int.ofNat (tfAllow evm cd - tfValueWord cd).toNat)) :=
  subSourceOk (by simp [evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert])
    (tf_value evm evm cd) hok

theorem tf_assignAllowance (evm : Evm fork Meter) (cd : ByteArray) :
    assignStorageRef? vyperERC20Config (tfF2 evm cd imms) evm .storage
        (allowanceRef (.var "from") sender)
        (.int (Int.ofNat (tfAllow evm cd - tfValueWord cd).toNat)) =
      .ok (tfF2 evm cd imms, tfE1 evm cd) :=
  assign_allowance rfl (by simp)
    (by simp [evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert]) (evalExpr_sender evm) _

theorem tf_balance1 (evm : Evm fork Meter) (cd : ByteArray) :
    evalExpr? vyperERC20Config (tfF2 evm cd imms) (tfE1 evm cd)
        (.storage (balanceOfRef (.var "from"))) =
      .ok (.int (Int.ofNat (tfBal1 evm cd).toNat)) :=
  evalExpr_balanceOf rfl (by simp)
    (by simp [evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert])

theorem tf_debitBalance (evm : Evm fork Meter) (cd : ByteArray) (hok : tfBal1Ok evm cd) :
    evalExpr? vyperERC20Config (tfF2 evm cd imms) (tfE1 evm cd)
        (valueInUInt256 (.binary .sub (.storage (balanceOfRef (.var "from"))) (.var "value"))) =
      .ok (.int (Int.ofNat (tfBal1 evm cd - tfValueWord cd).toNat)) :=
  checkedSubSourceOk (tf_balance1 evm cd) (tf_value evm _ cd) hok

theorem tf_debitBalance_revert (evm : Evm fork Meter) (cd : ByteArray) (hlt : ¬ tfBal1Ok evm cd) :
    evalExpr? vyperERC20Config (tfF2 evm cd imms) (tfE1 evm cd)
        (valueInUInt256 (.binary .sub (.storage (balanceOfRef (.var "from"))) (.var "value"))) =
      .revert :=
  checkedSubSourceUnderflow (tf_balance1 evm cd) (tf_value evm _ cd) (Nat.lt_of_not_le hlt)

theorem tf_assignBalance (evm : Evm fork Meter) (cd : ByteArray) :
    assignStorageRef? vyperERC20Config (tfF2 evm cd imms) (tfE1 evm cd) .storage
        (balanceOfRef (.var "from")) (.int (Int.ofNat (tfBal1 evm cd - tfValueWord cd).toNat)) =
      .ok (tfF2 evm cd imms, tfE2 evm cd) :=
  assign_balanceOf rfl (by simp)
    (by simp [evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert]) _

theorem tf_toBalance (evm : Evm fork Meter) (cd : ByteArray) :
    evalExpr? vyperERC20Config (tfF2 evm cd imms) (tfE2 evm cd)
        (.storage (balanceOfRef (.var "to"))) =
      .ok (.int (Int.ofNat (tfToBal evm cd).toNat)) :=
  evalExpr_balanceOf rfl (by simp)
    (by simp [evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert])

theorem tf_newToBalance (evm : Evm fork Meter) (cd : ByteArray) (hfit : tfFits evm cd) :
    evalExpr? vyperERC20Config (tfF3 evm cd imms) (tfE2 evm cd)
        (valueInUInt256 (.binary .add (.var "toBalance") (.var "value"))) =
      .ok (.int (Int.ofNat (tfToBal evm cd + tfValueWord cd).toNat)) :=
  checkedAddSourceOk (by simp [evalExpr?, EvalResult.ofOption])
    (by simp [evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert]) hfit

theorem tf_newToBalance_revert (evm : Evm fork Meter) (cd : ByteArray) (hover : ¬ tfFits evm cd) :
    evalExpr? vyperERC20Config (tfF3 evm cd imms) (tfE2 evm cd)
        (valueInUInt256 (.binary .add (.var "toBalance") (.var "value"))) = .revert :=
  checkedAddSourceOverflow (a := tfToBal evm cd) (b := tfValueWord cd)
    (by simp [evalExpr?, EvalResult.ofOption])
    (by simp [evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert]) (by omega)

theorem tf_assignTo (evm : Evm fork Meter) (cd : ByteArray) :
    assignStorageRef? vyperERC20Config (tfF4 evm cd imms) (tfE2 evm cd) .storage
        (balanceOfRef (.var "to")) (.int (Int.ofNat (tfToBal evm cd + tfValueWord cd).toNat)) =
      .ok (tfF4 evm cd imms, tfE3 evm cd) :=
  assign_balanceOf rfl (by simp)
    (by simp [evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert]) _

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem tf_event (evm evm' : Evm fork Meter) (cd : ByteArray) :
    evalExprs? vyperERC20Config (tfF4 evm cd imms) evm' [.var "from", .var "to", .var "value"] =
      .ok [.address (toAddressMasked (tfFromWord cd)), .address (toAddressMasked (tfToWord cd)),
        .int (Int.ofNat (tfValueWord cd).toNat)] := by
  simp [evalExprs?, evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure,
    Std.HashMap.getElem_insert]

theorem vyperERC20TransferFromBodyReturns (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0) (ha : tfAllowOk evm cd) (hb : tfBalOk evm cd)
    (hb1 : tfBal1Ok evm cd) (hfit : tfFits evm cd) (hs : evm.message.isStatic = false) :
    ExecTransitionBody fork vyperERC20Config erc20Contract evm (transferFromStore cd)
      transferFromTransition.body
      (.returned (tfF4 evm cd imms) (tfE3 evm cd) (some [(.bool true)])) imms :=
  ExecFuncBody.execBlockRet <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (ExecStmt.letDecl (tf_currentAllowance evm cd)) <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      ((tf_require_allowance evm cd).trans (by rw [decide_eq_true ha]))) <|
    ExecBlock.consNormal (ExecStmt.letDecl (tf_fromBalance evm cd)) <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      ((tf_require_balance evm cd).trans (by rw [decide_eq_true hb]))) <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs) (tf_debitAllowance evm cd ha)
      (tf_assignAllowance evm cd)) <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs) (tf_debitBalance evm cd hb1)
      (tf_assignBalance evm cd)) <|
    ExecBlock.consNormal (ExecStmt.letDecl (tf_toBalance evm cd)) <|
    ExecBlock.consNormal (ExecStmt.letDecl (tf_newToBalance evm cd hfit)) <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs)
      (by simp [evalExpr?, EvalResult.ofOption]) (tf_assignTo evm cd)) <|
    ExecBlock.consNormal (ExecStmt.emit (by exact hs) (tf_event evm _ cd)) <|
    ExecBlock.consReturn (ExecStmt.return (by simp [evalExprs?, evalExpr?, EvalResult.bind, bind,
      pure]))

/-- Static mode: the body halts at its first storage write (the allowance). -/
theorem vyperERC20TransferFromBodyStatic (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0) (ha : tfAllowOk evm cd) (hb : tfBalOk evm cd)
    (hs : evm.message.isStatic = true) :
    ExecTransitionBody fork vyperERC20Config erc20Contract evm (transferFromStore cd)
      transferFromTransition.body .staticViolation imms :=
  ExecFuncBody.execBlockStatic <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (ExecStmt.letDecl (tf_currentAllowance evm cd)) <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      ((tf_require_allowance evm cd).trans (by rw [decide_eq_true ha]))) <|
    ExecBlock.consNormal (ExecStmt.letDecl (tf_fromBalance evm cd)) <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      ((tf_require_balance evm cd).trans (by rw [decide_eq_true hb]))) <|
    ExecBlock.consStatic (ExecStmt.assignStatic (tf_debitAllowance evm cd ha)
      (tf_assignAllowance evm cd) hs)

theorem vyperERC20TransferFromBodyReverts_allowance (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0) (ha : ¬ tfAllowOk evm cd) :
    ExecTransitionBody fork vyperERC20Config erc20Contract evm (transferFromStore cd)
      transferFromTransition.body .reverted imms :=
  ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (ExecStmt.letDecl (tf_currentAllowance evm cd)) <|
    ExecBlock.consRevert (ExecStmt.requireFalse
      ((tf_require_allowance evm cd).trans (by rw [decide_eq_false ha])))

theorem vyperERC20TransferFromBodyReverts_balance (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0) (ha : tfAllowOk evm cd) (hb : ¬ tfBalOk evm cd) :
    ExecTransitionBody fork vyperERC20Config erc20Contract evm (transferFromStore cd)
      transferFromTransition.body .reverted imms :=
  ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (ExecStmt.letDecl (tf_currentAllowance evm cd)) <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      ((tf_require_allowance evm cd).trans (by rw [decide_eq_true ha]))) <|
    ExecBlock.consNormal (ExecStmt.letDecl (tf_fromBalance evm cd)) <|
    ExecBlock.consRevert (ExecStmt.requireFalse
      ((tf_require_balance evm cd).trans (by rw [decide_eq_false hb])))

theorem vyperERC20TransferFromBodyReverts_underflow (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0) (ha : tfAllowOk evm cd) (hb : tfBalOk evm cd)
    (hb1 : ¬ tfBal1Ok evm cd) (hs : evm.message.isStatic = false) :
    ExecTransitionBody fork vyperERC20Config erc20Contract evm (transferFromStore cd)
      transferFromTransition.body .reverted imms :=
  ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (ExecStmt.letDecl (tf_currentAllowance evm cd)) <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      ((tf_require_allowance evm cd).trans (by rw [decide_eq_true ha]))) <|
    ExecBlock.consNormal (ExecStmt.letDecl (tf_fromBalance evm cd)) <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      ((tf_require_balance evm cd).trans (by rw [decide_eq_true hb]))) <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs) (tf_debitAllowance evm cd ha)
      (tf_assignAllowance evm cd)) <|
    ExecBlock.consRevert (ExecStmt.assignExprRevert (tf_debitBalance_revert evm cd hb1))

theorem vyperERC20TransferFromBodyReverts_overflow (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0) (ha : tfAllowOk evm cd) (hb : tfBalOk evm cd)
    (hb1 : tfBal1Ok evm cd) (hover : ¬ tfFits evm cd) (hs : evm.message.isStatic = false) :
    ExecTransitionBody fork vyperERC20Config erc20Contract evm (transferFromStore cd)
      transferFromTransition.body .reverted imms :=
  ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (ExecStmt.letDecl (tf_currentAllowance evm cd)) <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      ((tf_require_allowance evm cd).trans (by rw [decide_eq_true ha]))) <|
    ExecBlock.consNormal (ExecStmt.letDecl (tf_fromBalance evm cd)) <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      ((tf_require_balance evm cd).trans (by rw [decide_eq_true hb]))) <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs) (tf_debitAllowance evm cd ha)
      (tf_assignAllowance evm cd)) <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs) (tf_debitBalance evm cd hb1)
      (tf_assignBalance evm cd)) <|
    ExecBlock.consNormal (ExecStmt.letDecl (tf_toBalance evm cd)) <|
    ExecBlock.consRevert (ExecStmt.letDeclRevert (tf_newToBalance_revert evm cd hover))

end Stele

/-! ## The bytecode runs -/

/-- Block 461 in a static frame: its prefix up to the allowance `SSTORE`, which halts. -/
theorem vyperERC20TransferFrom_static461 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat}
    {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat}
    {x0 x1 x2 : U256} {R : List U256} {m469 : U256} {kb478 kb489 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hm469 : Holds mem 64 (wordBytes m469))
    (hk478 : Holds (writeWord (writeWord mem (32 : U256) m469) (0 : U256) (1 : U256)) 0 kb478)
    (hks478 : kb478.size = 64)
    (hk489 : Holds (writeWord (writeWord (writeWord (writeWord mem (32 : U256) m469) (0 : U256)
      (1 : U256)) (32 : U256) msg.caller.toU256) (0 : U256) (keccak kb478)) 0 kb489)
    (hks489 : kb489.size = 64)
    (hs : msg.isStatic = true)
    (h : RD fork vyperERC20Bytecode msg g e0 461 (x0 :: x1 :: x2 :: R) mem rdata st C) :
    RDstatic fork msg e0 := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 331) rfl).drop 90 461 rfl
  have r1 := r0.swap1 d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (1 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (64 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.mloadHolds d6.head hm469
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (32 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.mstoreW d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push0 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.mstoreW d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (64 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.push0 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.keccakHolds d13.head hk478 hks478 rfl
  have d14 := d13.next 1 rfl
  have r15 := r14.dup1 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.caller d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (32 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.mstoreW d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.push0 d18.head (by rd_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.mstoreW d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (64 : U256) d20.head d20.data (by rd_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.push0 d21.head (by rd_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.keccakHolds d22.head hk489 hks489 rfl
  have d23 := d22.next 1 rfl
  have r24 := r23.swap1 d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.pop d24.head
  have d25 := d24.next 1 rfl
  exact r25.sstoreStatic d25.head hs

/-! The memories of the run; `a` is the allowance the bytecode keeps at 128. -/

/-- The allowance slot's inner hash, `keccak(1 ++ from)`. -/
abbrev tfH1 (msg : Message fork) : U256 :=
  keccak (wordBytes 1 ++ wordBytes (tfFromWord msg.data))

abbrev tfMem364 (msg : Message fork) : ByteArray :=
  writeWord (dispMem 2) (64 : U256) (tfFromWord msg.data)

abbrev tfMemA1 (msg : Message fork) : ByteArray :=
  writeWord (tfMem364 msg) (96 : U256) (tfToWord msg.data)

abbrev tfMemA2 (msg : Message fork) : ByteArray :=
  writeWord (writeWord (tfMemA1 msg) (32 : U256) (tfFromWord msg.data)) (0 : U256) (1 : U256)

abbrev tfMemA3 (msg : Message fork) : ByteArray :=
  writeWord (writeWord (tfMemA2 msg) (32 : U256) msg.caller.toU256) (0 : U256) (tfH1 msg)

abbrev tfMem378 (msg : Message fork) (a : U256) : ByteArray :=
  writeWord (tfMemA3 msg) (128 : U256) a

abbrev tfMem423 (msg : Message fork) (a : U256) : ByteArray :=
  writeWord (writeWord (tfMem378 msg a) (32 : U256) (tfFromWord msg.data)) (0 : U256) (0 : U256)

abbrev tfMemB1 (msg : Message fork) (a : U256) : ByteArray :=
  writeWord (writeWord (tfMem423 msg a) (32 : U256) (tfFromWord msg.data)) (0 : U256) (1 : U256)

abbrev tfMemB2 (msg : Message fork) (a : U256) : ByteArray :=
  writeWord (writeWord (tfMemB1 msg a) (32 : U256) msg.caller.toU256) (0 : U256) (tfH1 msg)

abbrev tfMem461 (msg : Message fork) (a : U256) : ByteArray :=
  writeWord (writeWord (tfMemB2 msg a) (32 : U256) (tfFromWord msg.data)) (0 : U256) (0 : U256)

abbrev tfMem521 (msg : Message fork) (a : U256) : ByteArray :=
  writeWord (writeWord (tfMem461 msg a) (32 : U256) (tfToWord msg.data)) (0 : U256) (0 : U256)

theorem tfMem_mods (msg : Message fork) (a : U256) :
    (tfMem364 msg).size % 32 = 0 ∧ (tfMemA1 msg).size % 32 = 0 ∧ (tfMemA2 msg).size % 32 = 0 ∧
    (tfMemA3 msg).size % 32 = 0 ∧ (tfMem378 msg a).size % 32 = 0 ∧
    (tfMem423 msg a).size % 32 = 0 ∧ (tfMemB1 msg a).size % 32 = 0 ∧
    (tfMemB2 msg a).size % 32 = 0 ∧ (tfMem461 msg a).size % 32 = 0 ∧
    (tfMem521 msg a).size % 32 = 0 := by
  have := dispMem_mod 2 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> mem_mod

/-- The `from` word at 64, the `to` word at 96 and the allowance at 128 survive the scratch
    writes of the mapping hashes. -/
theorem tfMem_words (msg : Message fork) (a : U256) :
    Holds (tfMemA1 msg) 64 (wordBytes (tfFromWord msg.data)) ∧
    Holds (tfMem378 msg a) 64 (wordBytes (tfFromWord msg.data)) ∧
    Holds (tfMem423 msg a) 64 (wordBytes (tfFromWord msg.data)) ∧
    Holds (tfMem423 msg a) 128 (wordBytes a) ∧
    Holds (tfMemB2 msg a) 64 (wordBytes (tfFromWord msg.data)) ∧
    Holds (tfMem461 msg a) 96 (wordBytes (tfToWord msg.data)) ∧
    Holds (tfMem521 msg a) 96 (wordBytes (tfToWord msg.data)) ∧
    Holds (tfMem521 msg a) 64 (wordBytes (tfFromWord msg.data)) := by
  obtain ⟨m0, m1, m2, m3, m378, m423, mB1, mB2, m461, -⟩ := tfMem_mods msg a
  have hmod := dispMem_mod 2 (by decide)
  have f64 : Holds (tfMemA1 msg) 64 (wordBytes (tfFromWord msg.data)) :=
    (holds_writeWord hmod 64 _).writeWord m0 _ (by simp)
  have f64' : Holds (tfMem378 msg a) 64 (wordBytes (tfFromWord msg.data)) :=
    ((f64.scratch m1 (by simp) _ _).scratch m2 (by simp) _ _).writeWord m3 _ (by simp)
  have f64'' := f64'.scratch m378 (by simp) (tfFromWord msg.data) 0
  have g64 : Holds (tfMemB2 msg a) 64 (wordBytes (tfFromWord msg.data)) :=
    (f64''.scratch m423 (by simp) _ _).scratch mB1 (by simp) _ _
  have f96 : Holds (tfMem378 msg a) 96 (wordBytes (tfToWord msg.data)) :=
    (((holds_writeWord m0 96 _).scratch m1 (by simp) _ _).scratch m2 (by simp) _ _).writeWord
      m3 _ (by simp)
  have g96 : Holds (tfMem461 msg a) 96 (wordBytes (tfToWord msg.data)) :=
    (((f96.scratch m378 (by simp) _ _).scratch m423 (by simp) _ _).scratch mB1 (by simp) _
      _).scratch mB2 (by simp) _ _
  exact ⟨f64, f64', f64'', (holds_writeWord m3 128 a).scratch m378 (by simp) _ _, g64, g96,
    g96.scratch m461 (by simp) _ _, (g64.scratch mB2 (by simp) _ _).scratch m461 (by simp) _ _⟩

/-- The hash inputs of the run. -/
theorem tfMem_keys (msg : Message fork) (a : U256) :
    Holds (tfMemA2 msg) 0 (wordBytes 1 ++ wordBytes (tfFromWord msg.data)) ∧
    Holds (tfMemA3 msg) 0 (wordBytes (tfH1 msg) ++ wordBytes msg.caller.toU256) ∧
    Holds (tfMem423 msg a) 0 (wordBytes 0 ++ wordBytes (tfFromWord msg.data)) ∧
    Holds (tfMemB1 msg a) 0 (wordBytes 1 ++ wordBytes (tfFromWord msg.data)) ∧
    Holds (tfMemB2 msg a) 0 (wordBytes (tfH1 msg) ++ wordBytes msg.caller.toU256) ∧
    Holds (tfMem461 msg a) 0 (wordBytes 0 ++ wordBytes (tfFromWord msg.data)) ∧
    Holds (tfMem521 msg a) 0 (wordBytes 0 ++ wordBytes (tfToWord msg.data)) := by
  obtain ⟨-, m1, m2, -, m378, m423, mB1, mB2, m461, -⟩ := tfMem_mods msg a
  exact ⟨holds_writeWord_slot_key m1, holds_writeWord_slot_key m2,
    holds_writeWord_slot_key m378, holds_writeWord_slot_key m423, holds_writeWord_slot_key mB1,
    holds_writeWord_slot_key mB2, holds_writeWord_slot_key m461⟩

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

omit hF in
theorem tfSlotA (hc0 : (tfFromWord msg.data).toNat < 2 ^ 160) :
    keccak (wordBytes (tfH1 msg) ++ wordBytes msg.caller.toU256) =
      tfAllowSlot msg.caller msg.data := by
  rw [tfH1, allowanceOwnerSlot_word hc0]; rfl

omit hF in
theorem tfLoadA :
    state.getStorage msg.currentTarget (U256.toBeBytes (tfAllowSlot msg.caller msg.data)) =
      tfAllow (startFrame msg state substate g) msg.data :=
  loadEquiv (E := startFrame msg state substate g) (EVM.StateEquiv.refl _) _

omit hF in
theorem tfLoadF :
    state.getStorage msg.currentTarget (U256.toBeBytes (tfFromSlot msg.data)) =
      tfBal (startFrame msg state substate g) msg.data :=
  loadEquiv (E := startFrame msg state substate g) (EVM.StateEquiv.refl _) _

/-- The state after the allowance `SSTORE`. -/
abbrev tfSt1 (msg : Message fork) (state : TransactionState) (substate : Substate) (g : Nat) :
    TransactionState :=
  sstoreState state msg.currentTarget (U256.toBeBytes (tfAllowSlot msg.caller msg.data))
    (tfAllow (startFrame msg state substate g) msg.data - tfValueWord msg.data)

/-- The state after the `from` balance `SSTORE`. -/
abbrev tfSt2 (msg : Message fork) (state : TransactionState) (substate : Substate) (g : Nat) :
    TransactionState :=
  sstoreState (tfSt1 msg state substate g) msg.currentTarget (U256.toBeBytes (tfFromSlot msg.data))
    (tfBal1 (startFrame msg state substate g) msg.data - tfValueWord msg.data)

omit hF in
theorem tfEquiv1 :
    EVM.StateEquiv (tfSt1 msg state substate g) (tfE1 (startFrame msg state substate g) msg.data).state :=
  storeEquiv (E := startFrame msg state substate g) (EVM.StateEquiv.refl _) _ _

omit hF in
theorem tfEquiv2 :
    EVM.StateEquiv (tfSt2 msg state substate g) (tfE2 (startFrame msg state substate g) msg.data).state :=
  storeEquiv tfEquiv1 _ _

omit hF in
theorem tfLoadF1 :
    (tfSt1 msg state substate g).getStorage msg.currentTarget (U256.toBeBytes (tfFromSlot msg.data)) =
      tfBal1 (startFrame msg state substate g) msg.data :=
  loadEquiv tfEquiv1 _

omit hF in
theorem tfLoadT :
    (tfSt2 msg state substate g).getStorage msg.currentTarget (U256.toBeBytes (tfToSlot msg.data)) =
      tfToBal (startFrame msg state substate g) msg.data :=
  loadEquiv tfEquiv2 _

/-- Past the guards: at block 378, the `to` word on the stack, `from` at 64. -/
theorem vyperERC20TransferFromX_at378 (hwv : msg.value = 0) (hsz : 100 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hc0 : (tfFromWord msg.data).toNat < 2 ^ 160)
    (hc1 : (tfToWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 343 2) :
    ∃ C, RD fork vyperERC20Bytecode msg g (startFrame msg state substate g) 378
      (tfToWord msg.data :: [solcSelectorWord msg]) (tfMem364 msg) .empty state C :=
  let ⟨_, h⟩ := hreach
  ⟨_, vyperERC20_block_364_fallthrough hF (by rd_ov) (shr160_eq_zero hc1)
    (vyperERC20_block_353_fallthrough hF (by rd_ov) (shr160_eq_zero hc0)
      (vyperERC20_block_343_fallthrough hF (by rd_ov) (guard_eq_zero (by decide) hwv hsz hsize)
        h))⟩

/-- Past the allowance check: at block 423, the allowance at 128. -/
theorem vyperERC20TransferFromX_at423 (hwv : msg.value = 0) (hsz : 100 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hc0 : (tfFromWord msg.data).toNat < 2 ^ 160)
    (hc1 : (tfToWord msg.data).toNat < 2 ^ 160)
    (ha : tfAllowOk (startFrame msg state substate g) msg.data)
    (hreach : AtEntry fork msg state substate g 343 2) :
    ∃ C, RD fork vyperERC20Bytecode msg g (startFrame msg state substate g) 423
      [solcSelectorWord msg] (tfMem378 msg (tfAllow (startFrame msg state substate g) msg.data))
      .empty state C := by
  obtain ⟨_, h⟩ := vyperERC20TransferFromX_at378 hF hwv hsz hsize hc0 hc1 hreach
  obtain ⟨-, -, -, m3, -⟩ := tfMem_mods msg 0
  obtain ⟨f64, -⟩ := tfMem_words msg 0
  obtain ⟨k2, k3, -⟩ := tfMem_keys msg 0
  obtain ⟨_, -, h423⟩ := vyperERC20_block_378_fallthrough hF (by rd_ov) f64 k2 (by simp) k3
    (by simp) (holds_writeWord m3 128 _)
    (by rw [tfSlotA hc0, tfLoadA]; exact ult_zero ha) h
  dsimp only [vyperERC20_block_378_fallthrough_memory, vyperERC20_block_378_fallthrough_stack]
    at h423
  rw [tfSlotA hc0, tfLoadA] at h423
  exact ⟨_, h423⟩

/-- The allowance check fails. -/
theorem vyperERC20TransferFromX_allowance (hwv : msg.value = 0) (hsz : 100 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hc0 : (tfFromWord msg.data).toNat < 2 ^ 160)
    (hc1 : (tfToWord msg.data).toNat < 2 ^ 160)
    (ha : ¬ tfAllowOk (startFrame msg state substate g) msg.data)
    (hreach : AtEntry fork msg state substate g 343 2) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := vyperERC20TransferFromX_at378 hF hwv hsz hsize hc0 hc1 hreach
  obtain ⟨-, -, -, m3, -⟩ := tfMem_mods msg 0
  obtain ⟨f64, -⟩ := tfMem_words msg 0
  obtain ⟨k2, k3, -⟩ := tfMem_keys msg 0
  obtain ⟨_, -, h801⟩ := vyperERC20_block_378_taken hF (by rd_ov) f64 k2 (by simp) k3
    (by simp) (holds_writeWord m3 128 _)
    (by rw [tfSlotA hc0, tfLoadA, ult_one (Nat.lt_of_not_le ha)]; decide) h
  exact vyperERC20_block_801 hF (by rd_ov) h801

/-- Past both checks and the checked `-` of the allowance: at block 461. -/
theorem vyperERC20TransferFromX_at461 (hwv : msg.value = 0) (hsz : 100 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hc0 : (tfFromWord msg.data).toNat < 2 ^ 160)
    (hc1 : (tfToWord msg.data).toNat < 2 ^ 160)
    (ha : tfAllowOk (startFrame msg state substate g) msg.data)
    (hb : tfBalOk (startFrame msg state substate g) msg.data)
    (hreach : AtEntry fork msg state substate g 343 2) :
    ∃ C, RD fork vyperERC20Bytecode msg g (startFrame msg state substate g) 461
      ((tfAllow (startFrame msg state substate g) msg.data - tfValueWord msg.data) ::
        tfValueWord msg.data :: tfAllow (startFrame msg state substate g) msg.data ::
        [solcSelectorWord msg])
      (tfMem423 msg (tfAllow (startFrame msg state substate g) msg.data)) .empty state C := by
  obtain ⟨_, h⟩ := vyperERC20TransferFromX_at423 hF hwv hsz hsize hc0 hc1 ha hreach
  obtain ⟨-, f64', -, f128, -⟩ := tfMem_words msg (tfAllow (startFrame msg state substate g) msg.data)
  obtain ⟨-, -, k423, -⟩ := tfMem_keys msg (tfAllow (startFrame msg state substate g) msg.data)
  obtain ⟨_, -, h445⟩ := vyperERC20_block_423_fallthrough hF (by rd_ov) f64' k423 (by simp)
    (by rw [balanceOfSlot_word hc0, tfLoadF]; exact ult_zero hb) h
  exact ⟨_, vyperERC20_block_445_fallthrough hF (by rd_ov) f128 (gt_sub_self_zero ha) h445⟩

/-- The balance check fails. -/
theorem vyperERC20TransferFromX_balance (hwv : msg.value = 0) (hsz : 100 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hc0 : (tfFromWord msg.data).toNat < 2 ^ 160)
    (hc1 : (tfToWord msg.data).toNat < 2 ^ 160)
    (ha : tfAllowOk (startFrame msg state substate g) msg.data)
    (hb : ¬ tfBalOk (startFrame msg state substate g) msg.data)
    (hreach : AtEntry fork msg state substate g 343 2) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := vyperERC20TransferFromX_at423 hF hwv hsz hsize hc0 hc1 ha hreach
  obtain ⟨-, f64', -⟩ := tfMem_words msg (tfAllow (startFrame msg state substate g) msg.data)
  obtain ⟨-, -, k423, -⟩ := tfMem_keys msg (tfAllow (startFrame msg state substate g) msg.data)
  obtain ⟨_, -, h801⟩ := vyperERC20_block_423_taken hF (by rd_ov) f64' k423 (by simp)
    (by rw [balanceOfSlot_word hc0, tfLoadF, ult_one (Nat.lt_of_not_le hb)]; decide) h
  exact vyperERC20_block_801 hF (by rd_ov) h801

/-- Static, both checks pass: the allowance `SSTORE` halts. -/
theorem vyperERC20TransferFromX_static (hwv : msg.value = 0) (hsz : 100 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hc0 : (tfFromWord msg.data).toNat < 2 ^ 160)
    (hc1 : (tfToWord msg.data).toNat < 2 ^ 160)
    (ha : tfAllowOk (startFrame msg state substate g) msg.data)
    (hb : tfBalOk (startFrame msg state substate g) msg.data)
    (hs : msg.isStatic = true) (hreach : AtEntry fork msg state substate g 343 2) :
    RDstatic fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := vyperERC20TransferFromX_at461 hF hwv hsz hsize hc0 hc1 ha hb hreach
  obtain ⟨-, -, f64'', -⟩ := tfMem_words msg (tfAllow (startFrame msg state substate g) msg.data)
  obtain ⟨-, -, -, kB1, kB2, -⟩ :=
    tfMem_keys msg (tfAllow (startFrame msg state substate g) msg.data)
  exact vyperERC20TransferFrom_static461 hF (by rd_ov) f64'' kB1 (by simp) kB2 (by simp) hs h

/-- Non-static: the allowance `SSTORE`, then at block 521 with `from`'s re-read balance. -/
theorem vyperERC20TransferFromX_at521 (hwv : msg.value = 0) (hsz : 100 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hc0 : (tfFromWord msg.data).toNat < 2 ^ 160)
    (hc1 : (tfToWord msg.data).toNat < 2 ^ 160)
    (ha : tfAllowOk (startFrame msg state substate g) msg.data)
    (hb : tfBalOk (startFrame msg state substate g) msg.data)
    (hb1 : tfBal1Ok (startFrame msg state substate g) msg.data)
    (hs : msg.isStatic = false) (hreach : AtEntry fork msg state substate g 343 2) :
    ∃ C, RD fork vyperERC20Bytecode msg g (startFrame msg state substate g) 521
      ((tfBal1 (startFrame msg state substate g) msg.data - tfValueWord msg.data) ::
        tfValueWord msg.data :: tfBal1 (startFrame msg state substate g) msg.data ::
        tfFromSlot msg.data :: [solcSelectorWord msg])
      (tfMem461 msg (tfAllow (startFrame msg state substate g) msg.data)) .empty
      (tfSt1 msg state substate g) C := by
  obtain ⟨_, h⟩ := vyperERC20TransferFromX_at461 hF hwv hsz hsize hc0 hc1 ha hb hreach
  obtain ⟨-, -, f64'', -, g64, -⟩ :=
    tfMem_words msg (tfAllow (startFrame msg state substate g) msg.data)
  obtain ⟨-, -, -, kB1, kB2, k461, -⟩ :=
    tfMem_keys msg (tfAllow (startFrame msg state substate g) msg.data)
  obtain ⟨_, -, h521⟩ := vyperERC20_block_461_fallthrough hF (by rd_ov) f64'' kB1 (by simp) kB2
    (by simp) hs g64 k461 (by simp)
    (by rw [tfSlotA hc0, balanceOfSlot_word hc0, tfLoadF1]; exact gt_sub_self_zero hb1) h
  dsimp only [vyperERC20_block_461_fallthrough_memory, vyperERC20_block_461_fallthrough_stack]
    at h521
  rw [tfSlotA hc0, balanceOfSlot_word hc0, tfLoadF1] at h521
  exact ⟨_, h521⟩

/-- The re-read balance underflows: the checked `-` reverts. -/
theorem vyperERC20TransferFromX_underflow (hwv : msg.value = 0) (hsz : 100 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hc0 : (tfFromWord msg.data).toNat < 2 ^ 160)
    (hc1 : (tfToWord msg.data).toNat < 2 ^ 160)
    (ha : tfAllowOk (startFrame msg state substate g) msg.data)
    (hb : tfBalOk (startFrame msg state substate g) msg.data)
    (hb1 : ¬ tfBal1Ok (startFrame msg state substate g) msg.data)
    (hs : msg.isStatic = false) (hreach : AtEntry fork msg state substate g 343 2) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := vyperERC20TransferFromX_at461 hF hwv hsz hsize hc0 hc1 ha hb hreach
  obtain ⟨-, -, f64'', -, g64, -⟩ :=
    tfMem_words msg (tfAllow (startFrame msg state substate g) msg.data)
  obtain ⟨-, -, -, kB1, kB2, k461, -⟩ :=
    tfMem_keys msg (tfAllow (startFrame msg state substate g) msg.data)
  obtain ⟨_, -, h801⟩ := vyperERC20_block_461_taken hF (by rd_ov) f64'' kB1 (by simp) kB2
    (by simp) hs g64 k461 (by simp)
    (by rw [tfSlotA hc0, balanceOfSlot_word hc0, tfLoadF1,
      gt_sub_self_one (Nat.lt_of_not_le hb1)]; decide) h
  exact vyperERC20_block_801 hF (by rd_ov) h801

/-- Everything passes: the two balance `SSTORE`s, the event, and `return true`. -/
theorem vyperERC20X_transferFrom (hwv : msg.value = 0) (hsz : 100 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hc0 : (tfFromWord msg.data).toNat < 2 ^ 160)
    (hc1 : (tfToWord msg.data).toNat < 2 ^ 160)
    (ha : tfAllowOk (startFrame msg state substate g) msg.data)
    (hb : tfBalOk (startFrame msg state substate g) msg.data)
    (hb1 : tfBal1Ok (startFrame msg state substate g) msg.data)
    (hfit : tfFits (startFrame msg state substate g) msg.data)
    (hs : msg.isStatic = false) (hreach : AtEntry fork msg state substate g 343 2) :
    ∃ X, RDret fork msg (startFrame msg state substate g) X (wordBytes 1) ∧
      EVM.StateEquiv X (tfE3 (startFrame msg state substate g) msg.data).state := by
  obtain ⟨_, h⟩ := vyperERC20TransferFromX_at521 hF hwv hsz hsize hc0 hc1 ha hb hb1 hs hreach
  obtain ⟨-, -, -, -, -, -, -, -, -, m521⟩ :=
    tfMem_mods msg (tfAllow (startFrame msg state substate g) msg.data)
  obtain ⟨-, -, -, -, -, g96, h96, h64⟩ :=
    tfMem_words msg (tfAllow (startFrame msg state substate g) msg.data)
  obtain ⟨-, -, -, -, -, -, k521⟩ :=
    tfMem_keys msg (tfAllow (startFrame msg state substate g) msg.data)
  obtain ⟨_, -, h556⟩ := vyperERC20_block_521_fallthrough hF (by rd_ov) hs g96 k521 (by simp)
    (by rw [balanceOfSlot_word hc1, tfLoadT]; exact lt_add_self_zero hfit) h
  have hret := vyperERC20_block_556 hF (by rd_ov) hs h96 h64
    (holds_writeWord (size_grow_mod (size_writeWord_mod m521 160 _) _) 160 1) (size_wordBytes _)
    h556
  refine ⟨_, hret, ?_⟩
  rw [balanceOfSlot_word hc1, tfLoadT]
  exact storeEquiv tfEquiv2 _ _

/-- The credit overflows: the checked `+` reverts. -/
theorem vyperERC20TransferFromX_overflow (hwv : msg.value = 0) (hsz : 100 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hc0 : (tfFromWord msg.data).toNat < 2 ^ 160)
    (hc1 : (tfToWord msg.data).toNat < 2 ^ 160)
    (ha : tfAllowOk (startFrame msg state substate g) msg.data)
    (hb : tfBalOk (startFrame msg state substate g) msg.data)
    (hb1 : tfBal1Ok (startFrame msg state substate g) msg.data)
    (hover : ¬ tfFits (startFrame msg state substate g) msg.data)
    (hs : msg.isStatic = false) (hreach : AtEntry fork msg state substate g 343 2) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := vyperERC20TransferFromX_at521 hF hwv hsz hsize hc0 hc1 ha hb hb1 hs hreach
  obtain ⟨-, -, -, -, -, g96, -⟩ :=
    tfMem_words msg (tfAllow (startFrame msg state substate g) msg.data)
  obtain ⟨-, -, -, -, -, -, k521⟩ :=
    tfMem_keys msg (tfAllow (startFrame msg state substate g) msg.data)
  obtain ⟨_, -, h801⟩ := vyperERC20_block_521_taken hF (by rd_ov) hs g96 k521 (by simp)
    (by rw [balanceOfSlot_word hc1, tfLoadT, u256_add_overflow_lt _ _ (Nat.le_of_not_lt hover)]
        decide) h
  exact vyperERC20_block_801 hF (by rd_ov) h801

theorem vyperERC20TransferFromX_guard (hg : msg.value ≠ 0 ∨ msg.data.size < 100)
    (hreach : AtEntry fork msg state substate g 343 2) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := hreach
  vyperERC20_block_801 hF (by rd_ov) (vyperERC20_block_343_taken hF (by rd_ov)
    (hg.elim guard_ne_zero_value (guard_ne_zero_short (by decide))) h)

theorem vyperERC20TransferFromX_noncanon0 (hwv : msg.value = 0) (hsz : 100 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hnc : ¬ (tfFromWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 343 2) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := hreach
  vyperERC20_block_801 hF (by rd_ov) (vyperERC20_block_353_taken hF (by rd_ov) (shr160_ne_zero hnc)
    (vyperERC20_block_343_fallthrough hF (by rd_ov) (guard_eq_zero (by decide) hwv hsz hsize) h))

theorem vyperERC20TransferFromX_noncanon1 (hwv : msg.value = 0) (hsz : 100 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hc0 : (tfFromWord msg.data).toNat < 2 ^ 160)
    (hnc : ¬ (tfToWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 343 2) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := hreach
  vyperERC20_block_801 hF (by rd_ov) (vyperERC20_block_364_taken hF (by rd_ov) (shr160_ne_zero hnc)
    (vyperERC20_block_353_fallthrough hF (by rd_ov) (shr160_eq_zero hc0)
      (vyperERC20_block_343_fallthrough hF (by rd_ov) (guard_eq_zero (by decide) hwv hsz hsize)
        h)))

end Runs

/-! ## Refinement -/

theorem vyperERC20Dispatch_transferFrom {cd : ByteArray}
    (hsel : (transferFromSel == cd.extract 0 4) = true) :
    dispatchMsg erc20Contract cd = some transferFromTransition := by
  have hcd : cd.extract 0 4 = transferFromSel := (byteArray_eq_of_beq hsel).symm
  rw [vyperERC20Dispatch_eq, hcd]; decide +kernel

/-- `transferFrom(address,address,uint256)` refines its transition. -/
theorem vyperERC20TransferFromBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} (hcode : msg.code = vyperERC20Bytecode)
    (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg transferFromSel) :
    runtimeRefinementFor fork vyperERC20Config erc20Contract msg state substate g held := by
  have hreach := vyperERC20ReachTransferFrom hF (state := state) (substate := substate) hcode held
    hsel
  have hd := vyperERC20Dispatch_transferFrom hsel
  have hsz4 := selIs_size rfl hsel
  by_cases hwv : msg.value = 0
  swap
  · exact Reasoning.VyperDispatch.RDrev.reEquivOfDispatch hd
      (fun _ => vyperERC20BodyReverts_nonPayable _ (by simp [erc20Contract]) _ _ hwv)
      (vyperERC20TransferFromX_guard hF (Or.inl hwv) hreach)
  by_cases hsz : 100 ≤ msg.data.size
  swap
  · exact (vyperERC20TransferFromX_guard hF (Or.inr (by omega)) hreach).reEquivDecodingFailed hd
      (vyperERC20Decode_transferFrom_short hsz4 (by omega))
  by_cases hc0 : (tfFromWord msg.data).toNat < 2 ^ 160
  swap
  · exact (vyperERC20TransferFromX_noncanon0 hF hwv hsz hsize hc0 hreach).reEquivDecodingFailed hd
      (vyperERC20Decode_transferFrom_noncanon0 hsz hc0)
  by_cases hc1 : (tfToWord msg.data).toNat < 2 ^ 160
  swap
  · exact (vyperERC20TransferFromX_noncanon1 hF hwv hsz hsize hc0 hc1
      hreach).reEquivDecodingFailed hd (vyperERC20Decode_transferFrom_noncanon1 hsz hc0 hc1)
  have hdec := vyperERC20Decode_transferFrom_ok hsz hc0 hc1
  by_cases ha : tfAllowOk (startFrame msg state substate g) msg.data
  swap
  · exact (vyperERC20TransferFromX_allowance hF hwv hsz hsize hc0 hc1 ha
      hreach).reEquivExecutionRevert hd hdec
      (vyperERC20TransferFromBodyReverts_allowance _ msg.data hwv ha)
  by_cases hb : tfBalOk (startFrame msg state substate g) msg.data
  swap
  · exact (vyperERC20TransferFromX_balance hF hwv hsz hsize hc0 hc1 ha hb
      hreach).reEquivExecutionRevert hd hdec
      (vyperERC20TransferFromBodyReverts_balance _ msg.data hwv ha hb)
  cases hs : msg.isStatic
  swap
  · exact (vyperERC20TransferFromX_static hF hwv hsz hsize hc0 hc1 ha hb hs
      hreach).reEquivStaticHalt hd hdec
      (vyperERC20TransferFromBodyStatic _ msg.data hwv ha hb hs)
  by_cases hb1 : tfBal1Ok (startFrame msg state substate g) msg.data
  swap
  · exact (vyperERC20TransferFromX_underflow hF hwv hsz hsize hc0 hc1 ha hb hb1 hs
      hreach).reEquivExecutionRevert hd hdec
      (vyperERC20TransferFromBodyReverts_underflow _ msg.data hwv ha hb hb1 hs)
  by_cases hfit : tfFits (startFrame msg state substate g) msg.data
  · obtain ⟨X, hret, hX⟩ :=
      vyperERC20X_transferFrom hF hwv hsz hsize hc0 hc1 ha hb hb1 hfit hs hreach
    exact hret.reEquivExecutionGen hd hdec
      (vyperERC20TransferFromBodyReturns (imms := ∅) _ msg.data hwv ha hb hb1 hfit hs) hX
      (returnEquiv_of_encode boolTrueReturnEncoding)
  · exact (vyperERC20TransferFromX_overflow hF hwv hsz hsize hc0 hc1 ha hb hb1 hfit hs
      hreach).reEquivExecutionRevert hd hdec
      (vyperERC20TransferFromBodyReverts_overflow _ msg.data hwv ha hb hb1 hfit hs)

end VyperERC20
