import Examples.VyperERC20.Common

/-! # Vyper ERC20 — `transfer(address,uint256)`

The bytecode run is bucket 3 (24) → 36 (call value and call data size) → 46 (the address check of
`to`) → 57 (`SLOAD` of the sender's balance, the `fromBalance >= value` check) → 80 (checked `-`)
→ 106 (`SSTORE` of the sender's balance, `SLOAD` of the recipient's, checked `+`) → 141 (`SSTORE` of
the recipient's balance, `LOG3`, `RETURN`), all generated block summaries.  A short balance or an
overflowing credit reverts at 801.  In a static frame the `SSTORE` of block 106 halts: the generator
emits no static variant, so that block's prefix up to the `SSTORE` is restated here
(`vyperERC20Transfer_static106`).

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

/-- The raw ABI words of `transfer`'s `to` and `value` arguments. -/
abbrev transferToWord (cd : ByteArray) : U256 := calldataWord cd 4
abbrev transferValueWord (cd : ByteArray) : U256 := calldataWord cd 36

abbrev transferStore (cd : ByteArray) : Store :=
  ((∅ : Store).insert "to" (.address (toAddressMasked (transferToWord cd)))).insert "value"
    (.int (Int.ofNat (transferValueWord cd).toNat))

/-- The balance slot of the recipient. -/
abbrev transferToSlot (cd : ByteArray) : U256 :=
  erc20BalanceOfSlot (.address (toAddressMasked (transferToWord cd)))

section Frames

variable {Meter : Type}

/-- The sender's balance. -/
abbrev transferFromBal (evm : Evm fork Meter) : U256 :=
  (ownStorage evm).load (erc20BalanceOfSlot (.address evm.message.caller))

/-- After `balanceOf[msg.sender] = fromBalance - value`. -/
abbrev transferAfterDebit (evm : Evm fork Meter) (cd : ByteArray) : Evm fork Meter :=
  setOwnStorage evm ((ownStorage evm).store (erc20BalanceOfSlot (.address evm.message.caller))
    (transferFromBal evm - transferValueWord cd))

/-- The recipient's balance after the debit. -/
abbrev transferToBal (evm : Evm fork Meter) (cd : ByteArray) : U256 :=
  (ownStorage (transferAfterDebit evm cd)).load (transferToSlot cd)

/-- After `balanceOf[to] = newToBalance`. -/
abbrev transferAfterCredit (evm : Evm fork Meter) (cd : ByteArray) : Evm fork Meter :=
  setOwnStorage (transferAfterDebit evm cd) ((ownStorage (transferAfterDebit evm cd)).store
    (transferToSlot cd) (transferToBal evm cd + transferValueWord cd))

abbrev transferEnough (evm : Evm fork Meter) (cd : ByteArray) : Prop :=
  (transferValueWord cd).toNat ≤ (transferFromBal evm).toNat

abbrev transferFits (evm : Evm fork Meter) (cd : ByteArray) : Prop :=
  (transferToBal evm cd).toNat + (transferValueWord cd).toNat < 2 ^ 256

end Frames

/-! ## ABI decoding -/

theorem vyperERC20Decode_transfer_ok {cd : ByteArray} (hsz : 68 ≤ cd.size)
    (hc : (transferToWord cd).toNat < 2 ^ 160) :
    vyperERC20Config.externalABI.decodeCalldata? (transferTransition.params.map Param.name)
      (transitionSignature transferTransition).paramTypes cd = some (transferStore cd) := by
  show decodeCalldataWithMode .vyper ["to", "value"] [.elem .address, abiUInt256] cd = _
  rw [decodeCalldataWithMode_vyper_addr_uint256_ok hsz hc, toBE_twenty_eq_toAddressMasked]

theorem vyperERC20Decode_transfer_short {cd : ByteArray} (hsz4 : 4 ≤ cd.size)
    (hsz : cd.size < 68) :
    vyperERC20Config.externalABI.decodeCalldata? (transferTransition.params.map Param.name)
      (transitionSignature transferTransition).paramTypes cd = none :=
  decodeCalldataWithMode_vyper_addr_uint256_none_short hsz4 hsz

theorem vyperERC20Decode_transfer_noncanon {cd : ByteArray} (hsz : 68 ≤ cd.size)
    (hnc : ¬ (transferToWord cd).toNat < 2 ^ 160) :
    vyperERC20Config.externalABI.decodeCalldata? (transferTransition.params.map Param.name)
      (transitionSignature transferTransition).paramTypes cd = none :=
  decodeCalldataWithMode_vyper_addr_uint256_none_noncanon hsz hnc

/-! ## The Stele body -/

section Stele

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {imms : Store}

/-- The frames of the body: the arguments, then `fromBalance`, `toBalance`, `newToBalance`. -/
abbrev transferF0 (cd : ByteArray) (imms : Store) : Frame :=
  { contract := erc20Contract, locals := transferStore cd, immutables := imms }

abbrev transferF1 (evm : Evm fork Meter) (cd : ByteArray) (imms : Store) : Frame :=
  { transferF0 cd imms with
    locals := (transferStore cd).insert "fromBalance" (.int (Int.ofNat (transferFromBal evm).toNat)) }

abbrev transferF2 (evm : Evm fork Meter) (cd : ByteArray) (imms : Store) : Frame :=
  { transferF1 evm cd imms with
    locals := (transferF1 evm cd imms).locals.insert "toBalance"
      (.int (Int.ofNat (transferToBal evm cd).toNat)) }

abbrev transferF3 (evm : Evm fork Meter) (cd : ByteArray) (imms : Store) : Frame :=
  { transferF2 evm cd imms with
    locals := (transferF2 evm cd imms).locals.insert "newToBalance"
      (.int (Int.ofNat (transferToBal evm cd + transferValueWord cd).toNat)) }

theorem transfer_fromBalance (evm : Evm fork Meter) (cd : ByteArray) :
    evalExpr? vyperERC20Config (transferF0 cd imms) evm (.storage (balanceOfRef sender)) =
      .ok (.int (Int.ofNat (transferFromBal evm).toNat)) :=
  evalExpr_balanceOf rfl (by simp) (evalExpr_sender evm)

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem transfer_F1_fromBalance (evm evm' : Evm fork Meter) (cd : ByteArray) :
    evalExpr? vyperERC20Config (transferF1 evm cd imms) evm' (.var "fromBalance") =
      .ok (.int (Int.ofNat (transferFromBal evm).toNat)) := by
  simp [evalExpr?, EvalResult.ofOption]

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem transfer_F1_value (evm evm' : Evm fork Meter) (cd : ByteArray) :
    evalExpr? vyperERC20Config (transferF1 evm cd imms) evm' (.var "value") =
      .ok (.int (Int.ofNat (transferValueWord cd).toNat)) := by
  simp [evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert]

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem transfer_event (evm evm' : Evm fork Meter) (cd : ByteArray) :
    evalExprs? vyperERC20Config (transferF3 evm cd imms) evm' [sender, .var "to", .var "value"] =
      .ok [.address evm'.message.caller, .address (toAddressMasked (transferToWord cd)),
        .int (Int.ofNat (transferValueWord cd).toNat)] := by
  simp [evalExprs?, sender, ERC20.sender, evalExpr?, envValue, EvalResult.ofOption,
    EvalResult.bind, bind, pure, Std.HashMap.getElem_insert]

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem transfer_require (evm : Evm fork Meter) (cd : ByteArray) :
    evalExpr? vyperERC20Config (transferF1 evm cd imms) evm
        (.binary .ge (.var "fromBalance") (.var "value")) =
      .ok (.bool (decide (transferEnough evm cd))) := by
  simp only [evalExpr?, transfer_F1_fromBalance, transfer_F1_value, bind, EvalResult.bind,
    evalBinaryOp?]
  simp

theorem transfer_debit (evm : Evm fork Meter) (cd : ByteArray) (henough : transferEnough evm cd) :
    evalExpr? vyperERC20Config (transferF1 evm cd imms) evm
        (.binary .sub (.var "fromBalance") (.var "value")) =
      .ok (.int (Int.ofNat (transferFromBal evm - transferValueWord cd).toNat)) :=
  subSourceOk (transfer_F1_fromBalance evm evm cd) (transfer_F1_value evm evm cd) henough

theorem transfer_assignSender (evm : Evm fork Meter) (cd : ByteArray) :
    assignStorageRef? vyperERC20Config (transferF1 evm cd imms) evm .storage (balanceOfRef sender)
        (.int (Int.ofNat (transferFromBal evm - transferValueWord cd).toNat)) =
      .ok (transferF1 evm cd imms, transferAfterDebit evm cd) :=
  assign_balanceOf rfl (by simp) (evalExpr_sender evm) _

theorem transfer_toBalance (evm : Evm fork Meter) (cd : ByteArray) :
    evalExpr? vyperERC20Config (transferF1 evm cd imms) (transferAfterDebit evm cd)
        (.storage (balanceOfRef (.var "to"))) =
      .ok (.int (Int.ofNat (transferToBal evm cd).toNat)) :=
  evalExpr_balanceOf rfl (by simp)
    (by simp [evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert])

theorem transfer_newToBalance (evm : Evm fork Meter) (cd : ByteArray)
    (hfit : transferFits evm cd) :
    evalExpr? vyperERC20Config (transferF2 evm cd imms) (transferAfterDebit evm cd)
        (valueInUInt256 (.binary .add (.var "toBalance") (.var "value"))) =
      .ok (.int (Int.ofNat (transferToBal evm cd + transferValueWord cd).toNat)) :=
  checkedAddSourceOk (by simp [evalExpr?, EvalResult.ofOption])
    (by simp [evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert]) hfit

theorem transfer_newToBalance_revert (evm : Evm fork Meter) (cd : ByteArray)
    (hover : ¬ transferFits evm cd) :
    evalExpr? vyperERC20Config (transferF2 evm cd imms) (transferAfterDebit evm cd)
        (valueInUInt256 (.binary .add (.var "toBalance") (.var "value"))) = .revert :=
  checkedAddSourceOverflow (a := transferToBal evm cd) (b := transferValueWord cd)
    (by simp [evalExpr?, EvalResult.ofOption])
    (by simp [evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert]) (by omega)

theorem transfer_assignTo (evm : Evm fork Meter) (cd : ByteArray) :
    assignStorageRef? vyperERC20Config (transferF3 evm cd imms) (transferAfterDebit evm cd) .storage
        (balanceOfRef (.var "to"))
        (.int (Int.ofNat (transferToBal evm cd + transferValueWord cd).toNat)) =
      .ok (transferF3 evm cd imms, transferAfterCredit evm cd) :=
  assign_balanceOf rfl (by simp)
    (by simp [evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert]) _

theorem vyperERC20TransferBodyReturns (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0) (henough : transferEnough evm cd) (hfit : transferFits evm cd)
    (hs : evm.message.isStatic = false) :
    ExecTransitionBody fork vyperERC20Config erc20Contract evm (transferStore cd)
      transferTransition.body
      (.returned (transferF3 evm cd imms) (transferAfterCredit evm cd) (some [(.bool true)]))
      imms :=
  ExecFuncBody.execBlockRet <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (ExecStmt.letDecl (transfer_fromBalance evm cd)) <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      ((transfer_require evm cd).trans (by rw [decide_eq_true henough]))) <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs) (transfer_debit evm cd henough)
      (transfer_assignSender evm cd)) <|
    ExecBlock.consNormal (ExecStmt.letDecl (transfer_toBalance evm cd)) <|
    ExecBlock.consNormal (ExecStmt.letDecl (transfer_newToBalance evm cd hfit)) <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs)
      (by simp [evalExpr?, EvalResult.ofOption]) (transfer_assignTo evm cd)) <|
    ExecBlock.consNormal (ExecStmt.emit (by exact hs) (transfer_event evm _ cd)) <|
    ExecBlock.consReturn (ExecStmt.return (by simp [evalExprs?, evalExpr?, EvalResult.bind, bind,
      pure]))

/-- Static mode: the body halts at its first storage write (the sender debit). -/
theorem vyperERC20TransferBodyStatic (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0) (henough : transferEnough evm cd)
    (hs : evm.message.isStatic = true) :
    ExecTransitionBody fork vyperERC20Config erc20Contract evm (transferStore cd)
      transferTransition.body .staticViolation imms :=
  ExecFuncBody.execBlockStatic <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (ExecStmt.letDecl (transfer_fromBalance evm cd)) <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      ((transfer_require evm cd).trans (by rw [decide_eq_true henough]))) <|
    ExecBlock.consStatic (ExecStmt.assignStatic (transfer_debit evm cd henough)
      (transfer_assignSender evm cd) hs)

theorem vyperERC20TransferBodyReverts_insufficient (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0) (hlt : ¬ transferEnough evm cd) :
    ExecTransitionBody fork vyperERC20Config erc20Contract evm (transferStore cd)
      transferTransition.body .reverted imms :=
  ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (ExecStmt.letDecl (transfer_fromBalance evm cd)) <|
    ExecBlock.consRevert (ExecStmt.requireFalse
      ((transfer_require evm cd).trans (by rw [decide_eq_false hlt])))

theorem vyperERC20TransferBodyReverts_overflow (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0) (henough : transferEnough evm cd)
    (hover : ¬ transferFits evm cd) (hs : evm.message.isStatic = false) :
    ExecTransitionBody fork vyperERC20Config erc20Contract evm (transferStore cd)
      transferTransition.body .reverted imms :=
  ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (ExecStmt.letDecl (transfer_fromBalance evm cd)) <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      ((transfer_require evm cd).trans (by rw [decide_eq_true henough]))) <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs) (transfer_debit evm cd henough)
      (transfer_assignSender evm cd)) <|
    ExecBlock.consNormal (ExecStmt.letDecl (transfer_toBalance evm cd)) <|
    ExecBlock.consRevert (ExecStmt.letDeclRevert (transfer_newToBalance_revert evm cd hover))

end Stele

/-! ## The bytecode runs -/

/-- Block 106 in a static frame: its prefix up to the sender's `SSTORE`, which halts. -/
theorem vyperERC20Transfer_static106 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat}
    {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat}
    {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024) (hs : msg.isStatic = true)
    (h : RD fork vyperERC20Bytecode msg g e0 106 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C) :
    RDstatic fork msg e0 := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 24) rfl).drop 58 106 rfl
  have r1 := r0.swap1 d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  exact r5.sstoreStatic d5.head hs

/-- The memories of the run. -/
abbrev transferMem57 (msg : Message fork) : ByteArray :=
  writeWord (writeWord (writeWord (dispMem 3) (64 : U256) (transferToWord msg.data)) (32 : U256)
    msg.caller.toU256) (0 : U256) (0 : U256)

abbrev transferMem80 (msg : Message fork) : ByteArray :=
  writeWord (writeWord (transferMem57 msg) (32 : U256) msg.caller.toU256) (0 : U256) (0 : U256)

abbrev transferMem106 (msg : Message fork) : ByteArray :=
  writeWord (writeWord (transferMem80 msg) (32 : U256) (transferToWord msg.data)) (0 : U256)
    (0 : U256)

theorem transferMem_facts (msg : Message fork) :
    Holds (transferMem57 msg) 0 (wordBytes 0 ++ wordBytes msg.caller.toU256) ∧
    Holds (transferMem80 msg) 0 (wordBytes 0 ++ wordBytes msg.caller.toU256) ∧
    Holds (transferMem80 msg) 64 (wordBytes (transferToWord msg.data)) ∧
    Holds (transferMem106 msg) 0 (wordBytes 0 ++ wordBytes (transferToWord msg.data)) ∧
    Holds (transferMem106 msg) 64 (wordBytes (transferToWord msg.data)) ∧
    (transferMem106 msg).size % 32 = 0 := by
  have hmod := dispMem_mod 3 (by decide)
  have m0 := size_writeWord_mod hmod 64 (transferToWord msg.data)
  have m57 : (transferMem57 msg).size % 32 = 0 := by mem_mod
  have m80 : (transferMem80 msg).size % 32 = 0 := by mem_mod
  have h57 : Holds (transferMem57 msg) 64 (wordBytes (transferToWord msg.data)) :=
    ((holds_writeWord hmod 64 _).writeWord m0 _ (by simp)).writeWord (by mem_mod) _ (by simp)
  have h80 : Holds (transferMem80 msg) 64 (wordBytes (transferToWord msg.data)) :=
    (h57.writeWord m57 _ (by simp)).writeWord (by mem_mod) _ (by simp)
  exact ⟨holds_writeWord_slot_key m0, holds_writeWord_slot_key m57, h80,
    holds_writeWord_slot_key m80,
    (h80.writeWord m80 _ (by simp)).writeWord (by mem_mod) _ (by simp), by mem_mod⟩

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

omit hF in
/-- The sender's balance, read at entry. -/
theorem transferLoad0 :
    state.getStorage msg.currentTarget (U256.toBeBytes (erc20BalanceOfSlot (.address msg.caller))) =
      transferFromBal (startFrame msg state substate g) :=
  loadEquiv (E := startFrame msg state substate g) (EVM.StateEquiv.refl _) _

/-- Past the guards: at block 57, the `to` word on the stack. -/
theorem vyperERC20TransferX_at57 (hwv : msg.value = 0) (hsz : 68 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hc : (transferToWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 36 3) :
    ∃ C, RD fork vyperERC20Bytecode msg g (startFrame msg state substate g) 57
      (transferToWord msg.data :: [solcSelectorWord msg]) (dispMem 3) .empty state C :=
  let ⟨_, h⟩ := hreach
  ⟨_, vyperERC20_block_46_fallthrough hF (by rd_ov) (shr160_eq_zero hc)
    (vyperERC20_block_36_fallthrough hF (by rd_ov) (guard_eq_zero (by decide) hwv hsz hsize) h)⟩

/-- Past the balance check and the checked `-`: at the sender's `SSTORE` (pc 106). -/
theorem vyperERC20TransferX_at106 (hwv : msg.value = 0) (hsz : 68 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hc : (transferToWord msg.data).toNat < 2 ^ 160)
    (henough : transferEnough (startFrame msg state substate g) msg.data)
    (hreach : AtEntry fork msg state substate g 36 3) :
    ∃ C, RD fork vyperERC20Bytecode msg g (startFrame msg state substate g) 106
      ((transferFromBal (startFrame msg state substate g) - transferValueWord msg.data) ::
        transferValueWord msg.data :: transferFromBal (startFrame msg state substate g) ::
        erc20BalanceOfSlot (.address msg.caller) :: [solcSelectorWord msg])
      (transferMem80 msg) .empty state C := by
  obtain ⟨_, h⟩ := vyperERC20TransferX_at57 hF hwv hsz hsize hc hreach
  obtain ⟨k57, k80, -⟩ := transferMem_facts msg
  have hle : (transferValueWord msg.data).toNat ≤ (state.getStorage msg.currentTarget
      (U256.toBeBytes (keccak (wordBytes 0 ++ wordBytes msg.caller.toU256)))).toNat := by
    rw [balanceOfSlot_caller, transferLoad0]; exact henough
  obtain ⟨_, -, h80⟩ := vyperERC20_block_57_fallthrough hF (by rd_ov) k57 (by simp)
    (ult_zero hle) h
  obtain ⟨_, -, h106⟩ := vyperERC20_block_80_fallthrough hF (by rd_ov) k80 (by simp)
    (gt_sub_self_zero hle) h80
  rw [← transferLoad0, ← balanceOfSlot_caller]
  exact ⟨_, h106⟩

/-- The balance check fails. -/
theorem vyperERC20TransferX_insufficient (hwv : msg.value = 0) (hsz : 68 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hc : (transferToWord msg.data).toNat < 2 ^ 160)
    (hlt : ¬ transferEnough (startFrame msg state substate g) msg.data)
    (hreach : AtEntry fork msg state substate g 36 3) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := vyperERC20TransferX_at57 hF hwv hsz hsize hc hreach
  obtain ⟨k57, -⟩ := transferMem_facts msg
  have hlt' : (state.getStorage msg.currentTarget
      (U256.toBeBytes (keccak (wordBytes 0 ++ wordBytes msg.caller.toU256)))).toNat <
      (transferValueWord msg.data).toNat := by
    rw [balanceOfSlot_caller, transferLoad0]; exact Nat.lt_of_not_le hlt
  obtain ⟨_, -, h801⟩ := vyperERC20_block_57_taken hF (by rd_ov) k57 (by simp)
    (by rw [ult_one hlt']; decide) h
  exact vyperERC20_block_801 hF (by rd_ov) h801

omit hF in
/-- The state after the sender's `SSTORE` reads like the debited frame. -/
theorem transferDebitEquiv :
    EVM.StateEquiv
      (sstoreState state msg.currentTarget
        (U256.toBeBytes (erc20BalanceOfSlot (.address msg.caller)))
        (transferFromBal (startFrame msg state substate g) - transferValueWord msg.data))
      (transferAfterDebit (startFrame msg state substate g) msg.data).state :=
  storeEquiv (E := startFrame msg state substate g) (EVM.StateEquiv.refl _) _ _

omit hF in
theorem transferLoad1 :
    (sstoreState state msg.currentTarget
        (U256.toBeBytes (erc20BalanceOfSlot (.address msg.caller)))
        (transferFromBal (startFrame msg state substate g) - transferValueWord msg.data)).getStorage
        msg.currentTarget (U256.toBeBytes (transferToSlot msg.data)) =
      transferToBal (startFrame msg state substate g) msg.data :=
  loadEquiv (storeEquiv (E := startFrame msg state substate g) (EVM.StateEquiv.refl _) _ _) _

/-- Non-static, enough balance, no overflow: both `SSTORE`s, the event, and `return true`. -/
theorem vyperERC20X_transfer (hwv : msg.value = 0) (hsz : 68 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hc : (transferToWord msg.data).toNat < 2 ^ 160)
    (henough : transferEnough (startFrame msg state substate g) msg.data)
    (hfit : transferFits (startFrame msg state substate g) msg.data)
    (hs : msg.isStatic = false) (hreach : AtEntry fork msg state substate g 36 3) :
    ∃ X, RDret fork msg (startFrame msg state substate g) X (wordBytes 1) ∧
      EVM.StateEquiv X (transferAfterCredit (startFrame msg state substate g) msg.data).state := by
  obtain ⟨_, h⟩ := vyperERC20TransferX_at106 hF hwv hsz hsize hc henough hreach
  obtain ⟨-, -, k64, k106, k106', m106⟩ := transferMem_facts msg
  obtain ⟨_, -, h141⟩ := vyperERC20_block_106_fallthrough hF (by rd_ov) hs k64 k106 (by simp)
    (by rw [balanceOfSlot_word hc, transferLoad1]; exact lt_add_self_zero hfit) h
  have hret := vyperERC20_block_141 hF (by rd_ov) hs k106'
    (holds_writeWord (size_grow_mod (size_writeWord_mod m106 96 _) _) 96 1) (size_wordBytes _) h141
  refine ⟨_, hret, ?_⟩
  rw [balanceOfSlot_word hc, transferLoad1]
  exact storeEquiv transferDebitEquiv _ _

/-- Non-static, enough balance, the credit overflows: the checked `+` reverts. -/
theorem vyperERC20TransferX_overflow (hwv : msg.value = 0) (hsz : 68 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hc : (transferToWord msg.data).toNat < 2 ^ 160)
    (henough : transferEnough (startFrame msg state substate g) msg.data)
    (hover : ¬ transferFits (startFrame msg state substate g) msg.data)
    (hs : msg.isStatic = false) (hreach : AtEntry fork msg state substate g 36 3) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := vyperERC20TransferX_at106 hF hwv hsz hsize hc henough hreach
  obtain ⟨-, -, k64, k106, -⟩ := transferMem_facts msg
  obtain ⟨_, -, h801⟩ := vyperERC20_block_106_taken hF (by rd_ov) hs k64 k106 (by simp)
    (by rw [balanceOfSlot_word hc, transferLoad1, u256_add_overflow_lt _ _ (Nat.le_of_not_lt hover)]; decide) h
  exact vyperERC20_block_801 hF (by rd_ov) h801

/-- Static, enough balance: the sender's `SSTORE` halts. -/
theorem vyperERC20TransferX_static (hwv : msg.value = 0) (hsz : 68 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hc : (transferToWord msg.data).toNat < 2 ^ 160)
    (henough : transferEnough (startFrame msg state substate g) msg.data)
    (hs : msg.isStatic = true) (hreach : AtEntry fork msg state substate g 36 3) :
    RDstatic fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := vyperERC20TransferX_at106 hF hwv hsz hsize hc henough hreach
  vyperERC20Transfer_static106 hF (by rd_ov) hs h

theorem vyperERC20TransferX_guard (hg : msg.value ≠ 0 ∨ msg.data.size < 68)
    (hreach : AtEntry fork msg state substate g 36 3) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := hreach
  vyperERC20_block_801 hF (by rd_ov) (vyperERC20_block_36_taken hF (by rd_ov)
    (hg.elim guard_ne_zero_value (guard_ne_zero_short (by decide))) h)

theorem vyperERC20TransferX_noncanon (hwv : msg.value = 0) (hsz : 68 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hnc : ¬ (transferToWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 36 3) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := hreach
  vyperERC20_block_801 hF (by rd_ov) (vyperERC20_block_46_taken hF (by rd_ov) (shr160_ne_zero hnc)
    (vyperERC20_block_36_fallthrough hF (by rd_ov) (guard_eq_zero (by decide) hwv hsz hsize) h))

end Runs

/-! ## Refinement -/

theorem vyperERC20Dispatch_transfer {cd : ByteArray}
    (hsel : (transferSel == cd.extract 0 4) = true) :
    dispatchMsg erc20Contract cd = some transferTransition := by
  have hcd : cd.extract 0 4 = transferSel := (byteArray_eq_of_beq hsel).symm
  rw [vyperERC20Dispatch_eq, hcd]; decide +kernel

/-- `transfer(address,uint256)` refines its transition. -/
theorem vyperERC20TransferBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} (hcode : msg.code = vyperERC20Bytecode)
    (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg transferSel) :
    runtimeRefinementFor fork vyperERC20Config erc20Contract msg state substate g held := by
  have hreach := vyperERC20ReachTransfer hF (state := state) (substate := substate) hcode held hsel
  have hd := vyperERC20Dispatch_transfer hsel
  have hsz4 := selIs_size rfl hsel
  by_cases hwv : msg.value = 0
  · by_cases hsz : 68 ≤ msg.data.size
    · by_cases hc : (transferToWord msg.data).toNat < 2 ^ 160
      · have hdec := vyperERC20Decode_transfer_ok hsz hc
        by_cases henough : transferEnough (startFrame msg state substate g) msg.data
        · cases hs : msg.isStatic
          · by_cases hfit : transferFits (startFrame msg state substate g) msg.data
            · obtain ⟨X, hret, hX⟩ :=
                vyperERC20X_transfer hF hwv hsz hsize hc henough hfit hs hreach
              exact hret.reEquivExecutionGen hd hdec
                (vyperERC20TransferBodyReturns (imms := ∅) _ msg.data hwv henough hfit hs) hX
                (returnEquiv_of_encode boolTrueReturnEncoding)
            · exact (vyperERC20TransferX_overflow hF hwv hsz hsize hc henough hfit hs
                hreach).reEquivExecutionRevert hd hdec
                (vyperERC20TransferBodyReverts_overflow _ msg.data hwv henough hfit hs)
          · exact (vyperERC20TransferX_static hF hwv hsz hsize hc henough hs
              hreach).reEquivStaticHalt hd hdec
              (vyperERC20TransferBodyStatic _ msg.data hwv henough hs)
        · exact (vyperERC20TransferX_insufficient hF hwv hsz hsize hc henough
            hreach).reEquivExecutionRevert hd hdec
            (vyperERC20TransferBodyReverts_insufficient _ msg.data hwv henough)
      · exact (vyperERC20TransferX_noncanon hF hwv hsz hsize hc hreach).reEquivDecodingFailed hd
          (vyperERC20Decode_transfer_noncanon hsz hc)
    · exact (vyperERC20TransferX_guard hF (Or.inr (by omega)) hreach).reEquivDecodingFailed hd
        (vyperERC20Decode_transfer_short hsz4 (by omega))
  · exact Reasoning.VyperDispatch.RDrev.reEquivOfDispatch hd
      (fun _ => vyperERC20BodyReverts_nonPayable _ (by simp [erc20Contract]) _ _ hwv)
      (vyperERC20TransferX_guard hF (Or.inl hwv) hreach)

end VyperERC20
